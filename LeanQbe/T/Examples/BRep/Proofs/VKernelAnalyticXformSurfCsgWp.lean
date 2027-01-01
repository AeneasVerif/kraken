/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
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
# FrameCalc V2.10 Surface & CSG DAG Transform WP Proofs (`9`–`10`) for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformSurfCsgWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) Tier-1 total-
correctness WP proofs for Functions `9`–`10` plus reusable array/slot separation lemmas:
9.  `vkax_xform_surf_wp` (**[EXPORT 2]**)
10. `vkax_xform_csg_wp` (**[EXPORT 3]**)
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Array, Slot, & Frame Separation-Logic Helpers (`vkax*`) -/

public theorem vkax_bv64_stride_add (base : BitVec 64) (stride k : Nat) :
    base + BitVec.ofNat 64 (stride * k) + BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_succ]
  omega

public theorem vkax_bv64_stride_succ (base : BitVec 64) (stride k : Nat) :
    base + BitVec.ofNat 64 (stride * (k + 1)) =
      base + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * k) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_succ]
  omega

public theorem vkax_bv64_mul_stride_eq {stride k : Nat}
    (hk : k < 2 ^ 50) (hs : stride < 2 ^ 12) :
    BitVec.ofNat 64 k * BitVec.ofNat 64 stride = BitVec.ofNat 64 (stride * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega),
      Nat.mul_comm, BitVec.toNat_ofNat]

public theorem vkax_sep_weaken_l' {P P' Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hw : ∀ m0, P m0 → P' m0) : (P' ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, u, d, hw m1 h1, h2⟩

public theorem vkax_sep_weaken_r' {P Q Q' : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hw : ∀ m0, Q m0 → Q' m0) : (P ⋆ Q') m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, u, d, h1, hw m2 h2⟩

public theorem vkax_sep_ex_l' {α : Type} {F : α → Mem 64 → Prop} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : ((fun mx => ∃ a, F a mx) ⋆ Q) m) : ∃ a, (F a ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, ⟨a, h1⟩, h2⟩ := sep_iff.mp h
  exact ⟨a, sep_iff.mpr ⟨m1, m2, u, d, h1, h2⟩⟩

public theorem vkax_arrayAt_append {α : Type} (stride : Nat)
    (P : BitVec 64 → α → Mem 64 → Prop) :
    ∀ (base : BitVec 64) (xs : List α) (x : α),
      VkaxArrayAt stride P base (xs ++ [x]) =
        (VkaxArrayAt stride P base xs ⋆ P (base + BitVec.ofNat 64 (stride * xs.length)) x)
  | base, [], x => by
      simp only [List.nil_append, VkaxArrayAt, List.length_nil, Nat.mul_zero]
      have h0 : base + BitVec.ofNat 64 0 = base := by simp
      rw [h0]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | base, y :: ys, x => by
      simp only [List.cons_append, VkaxArrayAt, List.length_cons]
      rw [vkax_arrayAt_append stride P (base + BitVec.ofNat 64 stride) ys x]
      rw [← vkax_bv64_stride_succ base stride ys.length]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkax_arrayAt_to_slotArray {α : Type} {stride : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop} {S : BitVec 64 → Mem 64 → Prop}
    (hw : ∀ p x m, P p x m → S p m) :
    ∀ {base : BitVec 64} {xs : List α} {m : Mem 64},
      VkaxArrayAt stride P base xs m → VkaxSlotArray stride S base xs.length m
  | _, [], _, h => h
  | base, x :: xs, m, h => by
      simp only [VkaxArrayAt, List.length_cons, VkaxSlotArray] at h ⊢
      exact vkax_sep_weaken_r' (vkax_sep_weaken_l' h fun _ h0 => hw base x _ h0)
        fun _ h1 => vkax_arrayAt_to_slotArray hw h1

public theorem vkax_arrayAt_to_arraySlots {α : Type} {words : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop}
    (hw : ∀ p x m, P p x m → VkaxWord64Slots p words m) :
    ∀ {base : BitVec 64} {xs : List α} {m : Mem 64},
      VkaxArrayAt (8 * words) P base xs m → VkaxArraySlots words base xs.length m
  | _, [], _, h => h
  | base, x :: xs, m, h => by
      simp only [VkaxArrayAt, List.length_cons, VkaxArraySlots] at h ⊢
      exact vkax_sep_weaken_r' (vkax_sep_weaken_l' h fun _ h0 => hw base x _ h0)
        fun _ h1 => vkax_arrayAt_to_arraySlots hw h1

public theorem vkax_arrayAt_to_surfSlots :
    ∀ {base : BitVec 64} {xs : List VkabSurfModel} {m : Mem 64},
      VkaxArrayAt 128 VkaxSurfAt base xs m → VkaxSurfSlots base xs.length m
  | _, [], _, h => h
  | base, x :: xs, m, h => by
      simp only [VkaxArrayAt, List.length_cons, VkaxSurfSlots] at h ⊢
      exact vkax_sep_weaken_r' (vkax_sep_weaken_l' h fun _ h0 => vkax_surfAt_to_slot h0)
        fun _ h1 => vkax_arrayAt_to_surfSlots h1

public theorem vkax_surfSlots_cons_at (base : BitVec 64) {k cap : Nat} (hk : k < cap) :
    VkaxSurfSlots (base + BitVec.ofNat 64 (128 * k)) (cap - k) =
      (VkaxSurfSlot (base + BitVec.ofNat 64 (128 * k)) ⋆
       VkaxSurfSlots (base + BitVec.ofNat 64 (128 * (k + 1))) (cap - (k + 1))) := by
  have hSub : cap - k = (cap - (k + 1)) + 1 := by omega
  rw [hSub, VkaxSurfSlots, vkax_bv64_stride_add base 128 k]

public theorem vkax_arraySlots_cons_at (words : Nat) (base : BitVec 64) {k cap : Nat}
    (hk : k < cap) :
    VkaxArraySlots words (base + BitVec.ofNat 64 (8 * words * k)) (cap - k) =
      (VkaxWord64Slots (base + BitVec.ofNat 64 (8 * words * k)) words ⋆
       VkaxArraySlots words (base + BitVec.ofNat 64 (8 * words * (k + 1))) (cap - (k + 1))) := by
  have hSub : cap - k = (cap - (k + 1)) + 1 := by omega
  rw [hSub, VkaxArraySlots, vkax_bv64_stride_add base (8 * words) k]

public theorem vkax_slotArray_cons_at (stride : Nat) (S : BitVec 64 → Mem 64 → Prop)
    (base : BitVec 64) {k cap : Nat} (hk : k < cap) :
    VkaxSlotArray stride S (base + BitVec.ofNat 64 (stride * k)) (cap - k) =
      (S (base + BitVec.ofNat 64 (stride * k)) ⋆
       VkaxSlotArray stride S (base + BitVec.ofNat 64 (stride * (k + 1))) (cap - (k + 1))) := by
  have hSub : cap - k = (cap - (k + 1)) + 1 := by omega
  rw [hSub, VkaxSlotArray, vkax_bv64_stride_add base stride k]

public theorem vkax_surfSlots_join :
    ∀ (base : BitVec 64) (a b : Nat) {m : Mem 64},
      (VkaxSurfSlots base a ⋆ VkaxSurfSlots (base + BitVec.ofNat 64 (128 * a)) b) m →
      VkaxSurfSlots base (a + b) m
  | base, 0, b, m, h => by
      simp only [VkaxSurfSlots, Nat.mul_zero, Nat.zero_add] at h ⊢
      have h0 : base + BitVec.ofNat 64 0 = base := by simp
      rw [h0] at h; fperm h
  | base, a + 1, b, m, h => by
      simp only [VkaxSurfSlots] at h
      rw [vkax_bv64_stride_succ base 128 a] at h
      have h1 : (VkaxSurfSlot base ⋆
          (VkaxSurfSlots (base + 128#64) a ⋆
           VkaxSurfSlots (base + 128#64 + BitVec.ofNat 64 (128 * a)) b)) m := by fperm h
      have h2 := vkax_sep_weaken_r' h1 fun _ hr => vkax_surfSlots_join (base + 128#64) a b hr
      rw [Nat.succ_add]; exact h2

public theorem vkax_arraySlots_join (words : Nat) :
    ∀ (base : BitVec 64) (a b : Nat) {m : Mem 64},
      (VkaxArraySlots words base a ⋆
       VkaxArraySlots words (base + BitVec.ofNat 64 (8 * words * a)) b) m →
      VkaxArraySlots words base (a + b) m
  | base, 0, b, m, h => by
      simp only [VkaxArraySlots, Nat.mul_zero, Nat.zero_add] at h ⊢
      have h0 : base + BitVec.ofNat 64 0 = base := by simp
      rw [h0] at h; fperm h
  | base, a + 1, b, m, h => by
      simp only [VkaxArraySlots] at h
      rw [vkax_bv64_stride_succ base (8 * words) a] at h
      have h1 : (VkaxWord64Slots base words ⋆
          (VkaxArraySlots words (base + BitVec.ofNat 64 (8 * words)) a ⋆
           VkaxArraySlots words (base + BitVec.ofNat 64 (8 * words) +
             BitVec.ofNat 64 (8 * words * a)) b)) m := by fperm h
      have h2 := vkax_sep_weaken_r' h1 fun _ hr =>
        vkax_arraySlots_join words (base + BitVec.ofNat 64 (8 * words)) a b hr
      rw [Nat.succ_add]; exact h2

public theorem vkax_slotArray_join (stride : Nat) (S : BitVec 64 → Mem 64 → Prop) :
    ∀ (base : BitVec 64) (a b : Nat) {m : Mem 64},
      (VkaxSlotArray stride S base a ⋆
       VkaxSlotArray stride S (base + BitVec.ofNat 64 (stride * a)) b) m →
      VkaxSlotArray stride S base (a + b) m
  | base, 0, b, m, h => by
      simp only [VkaxSlotArray, Nat.mul_zero, Nat.zero_add] at h ⊢
      have h0 : base + BitVec.ofNat 64 0 = base := by simp
      rw [h0] at h; fperm h
  | base, a + 1, b, m, h => by
      simp only [VkaxSlotArray] at h
      rw [vkax_bv64_stride_succ base stride a] at h
      have h1 : (S base ⋆
          (VkaxSlotArray stride S (base + BitVec.ofNat 64 stride) a ⋆
           VkaxSlotArray stride S (base + BitVec.ofNat 64 stride +
             BitVec.ofNat 64 (stride * a)) b)) m := by fperm h
      have h2 := vkax_sep_weaken_r' h1 fun _ hr =>
        vkax_slotArray_join stride S (base + BitVec.ofNat 64 stride) a b hr
      rw [Nat.succ_add]; exact h2

public theorem vkax_arrayAt_get_surf_fs :
    ∀ {base : BitVec 64} {xs : List VkabSurfModel} {i : Nat} (hi : i < xs.length)
      {R : Mem 64 → Prop} {m : Mem 64},
      (VkaxArrayAt 128 VkaxSurfAt base xs ⋆ R) m →
      loadVal m i64 (base + BitVec.ofNat 64 (128 * i) + 8#64) =
        some (BitVec.ofNat 64 (xs[i]'hi).frameScale)
  | base, x :: xs, 0, _, R, m, h => by
      simp only [VkaxArrayAt, Nat.mul_zero, List.getElem_cons_zero] at h ⊢
      have h0 : base + BitVec.ofNat 64 0 + 8#64 = base + 8#64 := by simp
      rw [h0]
      obtain ⟨m1, m2, hu, hdj, ⟨_, hC⟩, hR⟩ :=
        sep_iff.mp (fperm% h : (VkaxSurfAt base x ⋆ _) m)
      have h1 : (cell64 (base + 8#64) (BitVec.ofNat 64 x.frameScale) ⋆
          (cell (t := i32) base (BitVec.ofNat 32 x.surfId) ⋆
           cell (t := i32) (base + 4#64) (BitVec.ofNat 32 x.kind) ⋆
           cell64 (base + 16#64) (BitVec.ofInt 64 x.cx) ⋆
           cell64 (base + 24#64) (BitVec.ofInt 64 x.cy) ⋆
           cell64 (base + 32#64) (BitVec.ofInt 64 x.cz) ⋆
           cell64 (base + 40#64) (BitVec.ofInt 64 x.ux) ⋆
           cell64 (base + 48#64) (BitVec.ofInt 64 x.uy) ⋆
           cell64 (base + 56#64) (BitVec.ofInt 64 x.uz) ⋆
           cell64 (base + 64#64) (BitVec.ofInt 64 x.vx) ⋆
           cell64 (base + 72#64) (BitVec.ofInt 64 x.vy) ⋆
           cell64 (base + 80#64) (BitVec.ofInt 64 x.vz) ⋆
           cell64 (base + 88#64) (BitVec.ofInt 64 x.wx) ⋆
           cell64 (base + 96#64) (BitVec.ofInt 64 x.wy) ⋆
           cell64 (base + 104#64) (BitVec.ofInt 64 x.wz) ⋆
           cell64 (base + 112#64) (BitVec.ofInt 64 x.r1) ⋆
           cell64 (base + 120#64) (BitVec.ofInt 64 x.r2))) m1 := by fperm hC
      have hAll : ((cell64 (base + 8#64) (BitVec.ofNat 64 x.frameScale) ⋆ _) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu, hdj, h1, hR⟩
      exact loadVal_cell64 (fperm% hAll : (cell64 (base + 8#64) _ ⋆ _) m)
  | base, x :: xs, i + 1, hi, R, m, h => by
      simp only [VkaxArrayAt, List.getElem_cons_succ] at h ⊢
      rw [vkax_bv64_stride_succ base 128 i]
      exact vkax_arrayAt_get_surf_fs (Nat.lt_of_succ_lt_succ hi)
        (fperm% h : (VkaxArrayAt 128 VkaxSurfAt (base + 128#64) xs ⋆ _) m)

public theorem vkax_word64Slots_4_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxWord64Slots p 4 ⋆ R) m) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ R) m := by
  simp only [VkaxWord64Slots] at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, by fperm h⟩

public theorem vkax_word64Slots_8_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxWord64Slots p 8 ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
       cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ R) m := by
  simp only [VkaxWord64Slots] at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
      show p + 40#64 + 8#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
      show p + 48#64 + 8#64 = p + 56#64 by rw [BitVec.add_assoc]; rfl] at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  obtain ⟨w4, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 32#64) w mx) ⋆ _) m)
  obtain ⟨w5, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 40#64) w mx) ⋆ _) m)
  obtain ⟨w6, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 48#64) w mx) ⋆ _) m)
  obtain ⟨w7, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 56#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, by fperm h⟩

public theorem vkax_csgNodeAt_to_slots {p : BitVec 64} {nd : VkabCsgNodeModel} {m : Mem 64}
    (h : VkaxCsgNodeAt p nd m) : VkaxWord64Slots p 8 m := by
  rcases h with ⟨_, _, _, _, _, _, hC⟩
  have w : ∀ {a v : BitVec 64} {P : Mem 64 → Prop} {mx : Mem 64},
      (cell64 a v ⋆ P) mx → ((fun m0 => ∃ w, cell64 a w m0) ⋆ P) mx :=
    fun h0 => vkax_sep_weaken_l' h0 fun _ c => ⟨_, c⟩
  have h := w (fperm% hC : (cell64 p _ ⋆ _) m)
  have h := w (fperm% h : (cell64 (p + 8#64) _ ⋆ _) m)
  have h := w (fperm% h : (cell64 (p + 16#64) _ ⋆ _) m)
  have h := w (fperm% h : (cell64 (p + 24#64) _ ⋆ _) m)
  have h := w (fperm% h : (cell64 (p + 32#64) _ ⋆ _) m)
  have h := w (fperm% h : (cell64 (p + 40#64) _ ⋆ _) m)
  have h := w (fperm% h : (cell64 (p + 48#64) _ ⋆ _) m)
  have h := w (fperm% h : (cell64 (p + 56#64) _ ⋆ _) m)
  simp only [VkaxWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
      show p + 40#64 + 8#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
      show p + 48#64 + 8#64 = p + 56#64 by rw [BitVec.add_assoc]; rfl]
  fperm h

public theorem vkax_csgNodeAt_of_stores {p : BitVec 64} {nd : VkabCsgNodeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : nd.op < 2 ^ 64) (h1 : nd.leftIdx < 2 ^ 64) (h2 : nd.rightIdx < 2 ^ 64)
    (h3 : nd.hasSlab < 2 ^ 64) (h4 : vkabInI64 nd.zLo) (h5 : vkabInI64 nd.zHi)
    (hC : (cell64 p (BitVec.ofNat 64 nd.op) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 nd.leftIdx) ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 nd.rightIdx) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 nd.hasSlab) ⋆
           cell64 (p + 32#64) (BitVec.ofInt 64 nd.zLo) ⋆
           cell64 (p + 40#64) (BitVec.ofInt 64 nd.zHi) ⋆
           cell64 (p + 48#64) 0#64 ⋆ cell64 (p + 56#64) 0#64 ⋆ R) m) :
    (VkaxCsgNodeAt p nd ⋆ R) m := by
  obtain ⟨m1, m2, u, d, hm1, hm2⟩ := sep_iff.mp
    (fperm% hC : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆
      cell64 (p + 24#64) _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
      cell64 (p + 48#64) 0#64 ⋆ cell64 (p + 56#64) 0#64) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, u, d, ⟨h0, h1, h2, h3, h4, h5, hm1⟩, hm2⟩

public theorem vkax_frame_solidDesc {P R : Mem 64 → Prop} {p : BitVec 64}
    {sol : VkabSolidDescModel} {m : Mem 64}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkaxSolidDescRoAt p sol mR) :
    VkaxSolidDescRoAt p sol m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨sPtr, nPtr, hsNe, hnNe, hsLt, hnLt, l0, l1, l2, l3, hSurfs, hNodes⟩
  refine ⟨sPtr, nPtr, hsNe, hnNe, hsLt, hnLt,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    fun i hi => ?_, fun i hi => ?_⟩
  · rcases hSurfs i hi with ⟨hNe, hRng, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16⟩
    exact ⟨hNe, hRng, loadVal_frame hEq a0, loadVal_frame hEq a1, loadVal_frame hEq a2,
      loadVal_frame hEq a3, loadVal_frame hEq a4, loadVal_frame hEq a5, loadVal_frame hEq a6,
      loadVal_frame hEq a7, loadVal_frame hEq a8, loadVal_frame hEq a9, loadVal_frame hEq a10,
      loadVal_frame hEq a11, loadVal_frame hEq a12, loadVal_frame hEq a13, loadVal_frame hEq a14,
      loadVal_frame hEq a15, loadVal_frame hEq a16⟩
  · rcases hNodes i hi with ⟨b0, b1, b2, b3, b4, b5, l0', l1', l2', l3', l4', l5'⟩
    exact ⟨b0, b1, b2, b3, b4, b5, loadVal_frame hEq l0', loadVal_frame hEq l1',
      loadVal_frame hEq l2', loadVal_frame hEq l3', loadVal_frame hEq l4', loadVal_frame hEq l5'⟩

public theorem vkax_frame_csgOutHdr {P R : Mem 64 → Prop} {p sPtr nPtr outSolPtr : BitVec 64}
    {sCap nCap : Nat} {m : Mem 64}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkaxCsgOutHdrRoAt p sPtr nPtr outSolPtr sCap nCap mR) :
    VkaxCsgOutHdrRoAt p sPtr nPtr outSolPtr sCap nCap m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨a0, a1, a2, a3, a4, a5, l0, l1, l2, l3, l4⟩
  exact ⟨a0, a1, a2, a3, a4, a5, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4⟩

public theorem vkax_wp_udiv64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b.val ≠ 0#64) (hk : wp Γ Q X (k (a.val / b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64, args := (a, b, ()) } k) m := by
  exact ⟨hb, hk⟩

public theorem vkax_wp_sub64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k) m :=
  hk

/-! ## 2. Function 9: `brep_vkax_xform_surf` (**[EXPORT 2]**) -/
private theorem vkax_surf_orig_in64 {mat : VkaxMat3Model} {s : VkabSurfModel}
    (hMatOk : VkaxRigidMatOk mat) (hSurfOk : VkabSurfValid s) :
    vkabInI64 (vkaxXformSurf mat s).cx ∧
    vkabInI64 (vkaxXformSurf mat s).cy ∧
    vkabInI64 (vkaxXformSurf mat s).cz := by
  have hcB := vkax_mat_mul_vec_bound hMatOk
    hSurfOk.2.2.2.2.1 hSurfOk.2.2.2.2.2.1 hSurfOk.2.2.2.2.2.2.1
  dsimp only [vkaxMatMulVec, vkabCoordBound] at hcB
  have htx : -16384 ≤ mat.tx ∧ mat.tx ≤ 16384 := hMatOk.2.2.2.2.2.2.2.2.2.2.2.1
  have hty : -16384 ≤ mat.ty ∧ mat.ty ≤ 16384 := hMatOk.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htz : -16384 ≤ mat.tz ∧ mat.tz ≤ 16384 := hMatOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx := vkax_sdiv_pos_bound (v := mat.m00 * s.cx + mat.m01 * s.cy + mat.m02 * s.cz)
    (d := mat.s.natAbs) (B := 2 ^ 62) (by omega) (by decide)
  have hy := vkax_sdiv_pos_bound (v := mat.m10 * s.cx + mat.m11 * s.cy + mat.m12 * s.cz)
    (d := mat.s.natAbs) (B := 2 ^ 62) (by omega) (by decide)
  have hz := vkax_sdiv_pos_bound (v := mat.m20 * s.cx + mat.m21 * s.cy + mat.m22 * s.cz)
    (d := mat.s.natAbs) (B := 2 ^ 62) (by omega) (by decide)
  dsimp only [vkaxXformSurf, vkaxMatMulVec, vkabInI64]; omega
private theorem vkax_xform_surf_fields_eq (mat : VkaxMat3Model) (s : VkabSurfModel) :
    let ds := vkaxMatDetSign mat
    let ux := mat.m00 * s.ux + mat.m01 * s.uy + mat.m02 * s.uz
    let uy := mat.m10 * s.ux + mat.m11 * s.uy + mat.m12 * s.uz
    let uz := mat.m20 * s.ux + mat.m21 * s.uy + mat.m22 * s.uz
    let vx0 := mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz
    let vy0 := mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz
    let vz0 := mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz
    let vx := if ds < 0 then -vx0 else vx0
    let vy := if ds < 0 then -vy0 else vy0
    let vz := if ds < 0 then -vz0 else vz0
    let wx := mat.m00 * s.wx + mat.m01 * s.wy + mat.m02 * s.wz
    let wy := mat.m10 * s.wx + mat.m11 * s.wy + mat.m12 * s.wz
    let wz := mat.m20 * s.wx + mat.m21 * s.wy + mat.m22 * s.wz
    let g0 := mat.s.natAbs * s.frameScale
    let g9 := Nat.gcd
      (Nat.gcd (Nat.gcd
        (Nat.gcd (Nat.gcd
          (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd g0 ux.natAbs) uy.natAbs) uz.natAbs) vx.natAbs)
            vy.natAbs) vz.natAbs) wx.natAbs) wy.natAbs) wz.natAbs
    g9 = vkaxXformSurfGcd mat s ∧
    (vkaxXformSurf mat s).frameScale = g0 / g9 ∧
    (vkaxXformSurf mat s).ux = vkaxSDivPos ux g9 ∧
    (vkaxXformSurf mat s).uy = vkaxSDivPos uy g9 ∧
    (vkaxXformSurf mat s).uz = vkaxSDivPos uz g9 ∧
    (vkaxXformSurf mat s).vx = vkaxSDivPos vx g9 ∧
    (vkaxXformSurf mat s).vy = vkaxSDivPos vy g9 ∧
    (vkaxXformSurf mat s).vz = vkaxSDivPos vz g9 ∧
    (vkaxXformSurf mat s).wx = vkaxSDivPos wx g9 ∧
    (vkaxXformSurf mat s).wy = vkaxSDivPos wy g9 ∧
    (vkaxXformSurf mat s).wz = vkaxSDivPos wz g9 := by
  by_cases h : vkaxMatDetSign mat < 0 <;>
    simp [vkaxXformSurf, vkaxXformSurfGcd, vkaxMatMulVec, h]
private theorem vkax_wp_gcd_abs_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {acc : Nat} {v : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hGcdAbs : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec)
    (hAccLt : acc < 2 ^ 64) (hv62 : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (Nat.gcd acc v.natAbs), ())) m) :
    wp Γ Q X
      (Expr.call "brep_vkax_gcd_abs" (as := [i64, i64]) (bs := [i64])
        (Arg.var (BitVec.ofNat 64 acc), Arg.var (BitVec.ofInt 64 v), ()) k) m := by
  apply wp_call_of_spec; apply hGcdAbs; dsimp only [vals, Arg.val, vkaxGcdAbsSpec]
  rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega), vkax_bv64_ofNat_toNat hAccLt]
  exact ⟨hv62.1, hv62.2, hk⟩
private theorem vkax_wp_sdiv_store64 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {outPtr off oldV : BitVec 64} {v : Int} {g : Nat}
    {P : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hv62 : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62) (hgPos : 0 < g) (hgLt : g < 2 ^ 64)
    (hMem : (cell64 (outPtr + off) oldV ⋆ P) m)
    (hk : ∀ m', (cell64 (outPtr + off) (BitVec.ofInt 64 (vkaxSDivPos v g)) ⋆ P) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
        (Arg.var (BitVec.ofInt 64 v), Arg.var (BitVec.ofNat 64 g), ()) fun r =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outPtr, Arg.imm off, ()) } fun p =>
       Expr.store (t := i64) (Arg.var r.fst) (Arg.var p.fst) k) m := by
  apply wp_call_of_spec; apply hSDiv; dsimp only [vals, Arg.val, vkaxSDivPosSpec]
  rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega), vkax_bv64_ofNat_toNat hgLt]
  refine ⟨hv62.1, hv62.2, hgPos, ?_⟩
  apply vkax_wp_add64; dsimp only [Arg.val]
  exact vkax_wp_store64_cell hMem hk
private theorem vkax_wp_sdiv_exact {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v s : Int} {dBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hv62 : -(2 ^ 62 : Int) ≤ v ∧ v < 2 ^ 62) (hsLo : 1 ≤ s) (hsHi : s ≤ 2 ^ 20)
    (hdEq : dBv = BitVec.ofInt 64 s)
    (hBad : (v.natAbs / s.natAbs) * s.natAbs ≠ v.natAbs → Q (3#64, ()) m)
    (hk : (v.natAbs / s.natAbs) * s.natAbs = v.natAbs →
      wp Γ Q X (k (BitVec.ofInt 64 (vkaxSDivPos v s.natAbs), ())) m) :
    wp Γ Q X
      (Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
        (Arg.var (BitVec.ofInt 64 v), Arg.var dBv, ()) fun r =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var r.fst, Arg.var dBv, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var p.fst, Arg.var (BitVec.ofInt 64 v), ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ())) (k r)) m := by
  subst hdEq
  have hsPos : 0 < s.natAbs := by omega
  have hsToNat : (BitVec.ofInt 64 s).toNat = s.natAbs := by
    rw [show BitVec.ofInt 64 s = BitVec.ofNat 64 s.natAbs by
          rw [← vkax_bv64_ofInt_ofNat, Int.natAbs_of_nonneg (by omega)],
        vkax_bv64_ofNat_toNat (by omega)]
  apply wp_call_of_spec; apply hSDiv; dsimp only [vals, Arg.val, vkaxSDivPosSpec]
  rw [vkax_bv64_ofInt_toInt (by unfold vkabInI64; omega), hsToNat]
  refine ⟨hv62.1, hv62.2, hsPos, ?_⟩
  apply vkax_wp_mul64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hNe => ?_, fun hEq => ?_⟩
  · dsimp only [Arg.val] at hNe; rw [decide_eq_true_iff] at hNe
    exact hBad fun hD => hNe ((vkax_sdiv_pos_exact_iff hv62 hsLo hsHi).mpr hD)
  · dsimp only [Arg.val] at hEq; rw [decide_eq_false_iff_not, Classical.not_not] at hEq
    exact hk ((vkax_sdiv_pos_exact_iff hv62 hsLo hsHi).mp hEq)
private theorem vkax_wp_shift_bound_chk {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v : Int} {B : Nat} {eF : Expr Val Cont [i64]}
    (hv : vkabInI64 v) (hB : B < 2 ^ 60)
    (hBad : ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) → Q (3#64, ()) m)
    (hk : (-(B : Int) ≤ v ∧ v ≤ (B : Int)) → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (BitVec.ofInt 64 v),
                            Arg.imm (BitVec.ofNat 64 B), ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                   args := (Arg.var p.fst,
                            Arg.imm (BitVec.ofNat 64 (2 * B)), ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ())) eF) m := by
  apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hT => ?_, fun hF => ?_⟩
  · dsimp only [Arg.val] at hT
    exact hBad fun h => by
      have h0 := (vkax_bv64_ugt_shift_iff hv hB).mpr h
      change BitVec.ult (BitVec.ofNat 64 (2 * B))
        (BitVec.ofInt 64 v + BitVec.ofNat 64 B) = true at hT
      rw [h0] at hT; exact Bool.false_ne_true hT
  · dsimp only [Arg.val] at hF
    exact hk ((vkax_bv64_ugt_shift_iff hv hB).mp hF)
private theorem vkax_word64Slots_add_loc {a b : Nat} {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (VkaxWord64Slots p a ⋆ VkaxWord64Slots (p + BitVec.ofNat 64 (8 * a)) b ⋆ R) m) :
    (VkaxWord64Slots p (a + b) ⋆ R) m := by
  induction a generalizing p R with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkaxWord64Slots] at h ⊢; fperm h
  | succ k ih =>
    rw [Nat.succ_add]
    rw [show VkaxWord64Slots p (k + 1) =
      (fun m0 => ∃ w : BitVec 64, cell64 p w m0) ⋆ VkaxWord64Slots (p + 8#64) k from rfl] at h
    rw [show VkaxWord64Slots p (k + b + 1) =
      (fun m0 => ∃ w : BitVec 64, cell64 p w m0) ⋆ VkaxWord64Slots (p + 8#64) (k + b) from rfl]
    have hEq : p + BitVec.ofNat 64 (8 * (k + 1)) = p + 8#64 + BitVec.ofNat 64 (8 * k) := by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add]; exact congrArg (p + BitVec.ofNat 64 ·) (by omega)
    rw [hEq] at h
    have h1 := ih (p := p + 8#64) (R := (fun m0 => ∃ w : BitVec 64, cell64 p w m0) ⋆ R)
      (by fperm h)
    fperm h1
private theorem vkax_word64Slots_3_pack {p w0 w1 w2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m) :
    (VkaxWord64Slots p 3 ⋆ R) m := by
  have h0 := vkax_sep_weaken_l' (P' := fun m0 => ∃ w : BitVec 64, cell64 p w m0)
    (fperm% h : (cell64 p w0 ⋆ _) m) fun _ hx => Exists.intro w0 hx
  have h1 := vkax_sep_weaken_l' (P' := fun m0 => ∃ w : BitVec 64, cell64 (p + 8#64) w m0)
    (fperm% h0 : (cell64 (p + 8#64) w1 ⋆ _) m) fun _ hx => Exists.intro w1 hx
  have h2 := vkax_sep_weaken_l' (P' := fun m0 => ∃ w : BitVec 64, cell64 (p + 16#64) w m0)
    (fperm% h1 : (cell64 (p + 16#64) w2 ⋆ _) m) fun _ hx => Exists.intro w2 hx
  simp only [VkaxWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]; fperm h2
private theorem vkax_surfFrameOnlyAt_of_stores {p : BitVec 64} {s : VkabSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hRng : VkaxSurfInRange s)
    (h : (cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
          cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
          cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
          VkaxWord64Slots (p + 16#64) 3 ⋆
          cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
          cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆
          cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
          cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆
          cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
          cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆
          cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
          cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆
          cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
          cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
          cell64 (p + 120#64) (BitVec.ofInt 64 s.r2) ⋆ R) m) :
    (VkaxSurfFrameOnlyAt p s ⋆ R) m := by
  have hG : ((cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
      cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
      VkaxWord64Slots (p + 16#64) 3 ⋆
      cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
      cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆
      cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
      cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆
      cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
      cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆
      cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
      cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆
      cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
      cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
      cell64 (p + 120#64) (BitVec.ofInt 64 s.r2)) ⋆ R) m := by fperm h
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hG
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hRng, h1⟩, h2⟩
private theorem vkax_surfSlot_of_3vecs {p : BitVec 64} {w0 w1 : BitVec 32} {q0 q13 q14 : BitVec 64}
    {vu vv vw : VkabStepVec3Model} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
          cell64 (p + 8#64) q0 ⋆ VkaxWord64Slots (p + 16#64) 3 ⋆
          VkaxStepVec3At (p + 40#64) vu ⋆ VkaxStepVec3At (p + 64#64) vv ⋆
          VkaxStepVec3At (p + 88#64) vw ⋆ cell64 (p + 112#64) q13 ⋆
          cell64 (p + 120#64) q14 ⋆ R) m) :
    (VkaxSurfSlot p ⋆ R) m := by
  have hu' := vkax_sep_weaken_l' (fperm% h : (VkaxStepVec3At (p + 40#64) vu ⋆ _) m)
    fun _ hx => vkax_stepVec3At_to_slots hx
  have hv' := vkax_sep_weaken_l' (fperm% hu' : (VkaxStepVec3At (p + 64#64) vv ⋆ _) m)
    fun _ hx => vkax_stepVec3At_to_slots hx
  have hw' := vkax_sep_weaken_l' (fperm% hv' : (VkaxStepVec3At (p + 88#64) vw ⋆ _) m)
    fun _ hx => vkax_stepVec3At_to_slots hx
  have h2 : (VkaxWord64Slots (p + 112#64) 2 ⋆
      cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆ cell64 (p + 8#64) q0 ⋆
      VkaxWord64Slots (p + 16#64) 3 ⋆ VkaxWord64Slots (p + 40#64) 3 ⋆
      VkaxWord64Slots (p + 64#64) 3 ⋆ VkaxWord64Slots (p + 88#64) 3 ⋆ R) m := by
    have ha := vkax_sep_weaken_l' (P' := fun m0 => ∃ w : BitVec 64, cell64 (p + 112#64) w m0)
      (fperm% hw' : (cell64 (p + 112#64) q13 ⋆ _) m) fun _ hx => Exists.intro q13 hx
    have hb := vkax_sep_weaken_l' (P' := fun m0 => ∃ w : BitVec 64, cell64 (p + 120#64) w m0)
      (fperm% ha : (cell64 (p + 120#64) q14 ⋆ _) m) fun _ hx => Exists.intro q14 hx
    have h2Eq : VkaxWord64Slots (p + 112#64) 2 =
        ((fun m0 => ∃ w : BitVec 64, cell64 (p + 112#64) w m0) ⋆
         ((fun m0 => ∃ w : BitVec 64, cell64 (p + 120#64) w m0) ⋆ emp)) := by
      simp only [VkaxWord64Slots]; rw [show p + 112#64 + 8#64 = p + 120#64 by
        rw [BitVec.add_assoc]; rfl]
    rw [h2Eq]; fperm hb
  have h5 := vkax_word64Slots_add_loc (a := 3) (b := 2) (p := p + 88#64) (by
    rw [show p + 88#64 + BitVec.ofNat 64 (8 * 3) = p + 112#64 by rw [BitVec.add_assoc]; rfl]
    fperm h2)
  have h8 := vkax_word64Slots_add_loc (a := 3) (b := 5) (p := p + 64#64) (by
    rw [show p + 64#64 + BitVec.ofNat 64 (8 * 3) = p + 88#64 by rw [BitVec.add_assoc]; rfl]
    fperm h5)
  have h11 := vkax_word64Slots_add_loc (a := 3) (b := 8) (p := p + 40#64) (by
    rw [show p + 40#64 + BitVec.ofNat 64 (8 * 3) = p + 64#64 by rw [BitVec.add_assoc]; rfl]
    fperm h8)
  have h14 := vkax_word64Slots_add_loc (a := 3) (b := 11) (p := p + 16#64) (by
    rw [show p + 16#64 + BitVec.ofNat 64 (8 * 3) = p + 40#64 by rw [BitVec.add_assoc]; rfl]
    fperm h11)
  have hq0 := vkax_sep_weaken_l' (P' := fun m0 => ∃ w : BitVec 64, cell64 (p + 8#64) w m0)
    (fperm% h14 : (cell64 (p + 8#64) q0 ⋆ _) m) fun _ hx => Exists.intro q0 hx
  have hw0 := vkax_sep_weaken_l' (P' := fun m0 => ∃ w : BitVec 32, cell (t := i32) p w m0)
    (fperm% hq0 : (cell (t := i32) p w0 ⋆ _) m) fun _ hx => Exists.intro w0 hx
  have hw1 := vkax_sep_weaken_l' (P' := fun m0 => ∃ w : BitVec 32, cell (t := i32) (p + 4#64) w m0)
    (fperm% hw0 : (cell (t := i32) (p + 4#64) w1 ⋆ _) m) fun _ hx => Exists.intro w1 hx
  have h15 : VkaxWord64Slots (p + 8#64) 15 =
      (fun m0 => ∃ w : BitVec 64, cell64 (p + 8#64) w m0) ⋆ VkaxWord64Slots (p + 16#64) 14 := by
    rw [show VkaxWord64Slots (p + 8#64) 15 =
      (fun m0 => ∃ w : BitVec 64, cell64 (p + 8#64) w m0) ⋆
        VkaxWord64Slots (p + 8#64 + 8#64) 14 from rfl,
      show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
  unfold VkaxSurfSlot; rw [h15]; fperm hw1
private theorem vkax_wp_xform_surf_frame_store {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inPtr outPtr : BitVec 64} {mat : VkaxMat3Model} {s : VkabSurfModel}
    {R : Mem 64 → Prop} {g0 g9 : Nat} {ux uy uz vx vy vz wx wy wz : Int}
    {w0 w1 : BitVec 32} {q0 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : BitVec 64}
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hmC : (cell (t := i32) outPtr w0 ⋆ cell (t := i32) (outPtr + 4#64) w1 ⋆
            cell64 (outPtr + 8#64) q0 ⋆ VkaxWord64Slots (outPtr + 16#64) 3 ⋆
            cell64 (outPtr + 40#64) q4 ⋆ cell64 (outPtr + 48#64) q5 ⋆
            cell64 (outPtr + 56#64) q6 ⋆ cell64 (outPtr + 64#64) q7 ⋆
            cell64 (outPtr + 72#64) q8 ⋆ cell64 (outPtr + 80#64) q9 ⋆
            cell64 (outPtr + 88#64) q10 ⋆ cell64 (outPtr + 96#64) q11 ⋆
            cell64 (outPtr + 104#64) q12 ⋆ cell64 (outPtr + 112#64) q13 ⋆
            cell64 (outPtr + 120#64) q14 ⋆ R) m)
    (hSR0 : ∀ mR, R mR → VkaxSurfRoAt inPtr s mR)
    (hOutRng : VkaxSurfInRange { vkaxXformSurf mat s with cx := 0, cy := 0, cz := 0 })
    (hg9Pos : 0 < g9) (hg9Lt : g9 < 2 ^ 64)
    (hux62 : -(2 ^ 62 : Int) ≤ ux ∧ ux < 2 ^ 62)
    (huy62 : -(2 ^ 62 : Int) ≤ uy ∧ uy < 2 ^ 62)
    (huz62 : -(2 ^ 62 : Int) ≤ uz ∧ uz < 2 ^ 62)
    (hvx62 : -(2 ^ 62 : Int) ≤ vx ∧ vx < 2 ^ 62)
    (hvy62 : -(2 ^ 62 : Int) ≤ vy ∧ vy < 2 ^ 62)
    (hvz62 : -(2 ^ 62 : Int) ≤ vz ∧ vz < 2 ^ 62)
    (hwx62 : -(2 ^ 62 : Int) ≤ wx ∧ wx < 2 ^ 62)
    (hwy62 : -(2 ^ 62 : Int) ≤ wy ∧ wy < 2 ^ 62)
    (hwz62 : -(2 ^ 62 : Int) ≤ wz ∧ wz < 2 ^ 62)
    (hFsEq : (vkaxXformSurf mat s).frameScale = g0 / g9)
    (hUxEq : (vkaxXformSurf mat s).ux = vkaxSDivPos ux g9)
    (hUyEq : (vkaxXformSurf mat s).uy = vkaxSDivPos uy g9)
    (hUzEq : (vkaxXformSurf mat s).uz = vkaxSDivPos uz g9)
    (hVxEq : (vkaxXformSurf mat s).vx = vkaxSDivPos vx g9)
    (hVyEq : (vkaxXformSurf mat s).vy = vkaxSDivPos vy g9)
    (hVzEq : (vkaxXformSurf mat s).vz = vkaxSDivPos vz g9)
    (hWxEq : (vkaxXformSurf mat s).wx = vkaxSDivPos wx g9)
    (hWyEq : (vkaxXformSurf mat s).wy = vkaxSDivPos wy g9)
    (hWzEq : (vkaxXformSurf mat s).wz = vkaxSDivPos wz g9)
    (hRet : ∀ m', (VkaxSurfFrameOnlyAt outPtr
      { vkaxXformSurf mat s with cx := 0, cy := 0, cz := 0 } ⋆ R) m' → Q (1#64, ()) m') :
    let stepSt (off v : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm off, ()) } fun p =>
      Expr.store (t := i64) (Arg.var v) (Arg.var p.fst) nxt
    let stepDiv (off : BitVec 64) (v : Int) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
        (Arg.var (BitVec.ofInt 64 v), Arg.var (BitVec.ofNat 64 g9), ()) fun r =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm off, ()) } fun p =>
      Expr.store (t := i64) (Arg.var r.fst) (Arg.var p.fst) nxt
    let stepCp (off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm off, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun v =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm off, ()) } fun p =>
      Expr.store (t := i64) (Arg.var v) (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.load i32 (Arg.var inPtr) fun v0 =>
       Expr.store (t := i32) (Arg.var v0) (Arg.var outPtr)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var inPtr, Arg.imm 4, ()) } fun p =>
        Expr.load i32 (Arg.var p.fst) fun v1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 4, ()) } fun p =>
        Expr.store (t := i32) (Arg.var v1) (Arg.var p.fst)
        (stepSt 8 (BitVec.ofNat 64 (g0 / g9))
         (stepDiv 40 ux (stepDiv 48 uy (stepDiv 56 uz
          (stepDiv 64 vx (stepDiv 72 vy (stepDiv 80 vz
           (stepDiv 88 wx (stepDiv 96 wy (stepDiv 104 wz
            (stepCp 112 (stepCp 120 (Expr.ret (Arg.imm 1, ())))))))))))))))) m := by
  have hSR : ∀ {ms : Mem 64} {P : Mem 64 → Prop}, (P ⋆ R) ms → VkaxSurfRoAt inPtr s ms :=
    fun h => vkax_frame_surf h hSR0
  apply vkax_wp_load32 (hSR (fperm% hmC)).2.1
  refine vkax_wp_store32_cell (fperm% hmC : (cell (t := i32) outPtr w0 ⋆ _) m) fun m1 hm1 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 4 : BitVec 64) = inPtr + 4#64 from rfl]
  apply vkax_wp_load32 (hSR (fperm% hm1)).2.2.1
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 4 : BitVec 64) = outPtr + 4#64 from rfl]
  refine vkax_wp_store32_cell
    (fperm% hm1 : (cell (t := i32) (outPtr + 4#64) w1 ⋆ _) m1) fun m2 hm2 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 8 : BitVec 64) = outPtr + 8#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm2 : (cell64 (outPtr + 8#64) q0 ⋆ _) m2) fun m3 hm3 => ?_
  refine vkax_wp_sdiv_store64 hSDiv hux62 hg9Pos hg9Lt
    (fperm% hm3 : (cell64 (outPtr + 40#64) q4 ⋆ _) m3) fun m7 hm7 => ?_
  refine vkax_wp_sdiv_store64 hSDiv huy62 hg9Pos hg9Lt
    (fperm% hm7 : (cell64 (outPtr + 48#64) q5 ⋆ _) m7) fun m8 hm8 => ?_
  refine vkax_wp_sdiv_store64 hSDiv huz62 hg9Pos hg9Lt
    (fperm% hm8 : (cell64 (outPtr + 56#64) q6 ⋆ _) m8) fun m9 hm9 => ?_
  refine vkax_wp_sdiv_store64 hSDiv hvx62 hg9Pos hg9Lt
    (fperm% hm9 : (cell64 (outPtr + 64#64) q7 ⋆ _) m9) fun m10 hm10 => ?_
  refine vkax_wp_sdiv_store64 hSDiv hvy62 hg9Pos hg9Lt
    (fperm% hm10 : (cell64 (outPtr + 72#64) q8 ⋆ _) m10) fun m11 hm11 => ?_
  refine vkax_wp_sdiv_store64 hSDiv hvz62 hg9Pos hg9Lt
    (fperm% hm11 : (cell64 (outPtr + 80#64) q9 ⋆ _) m11) fun m12 hm12 => ?_
  refine vkax_wp_sdiv_store64 hSDiv hwx62 hg9Pos hg9Lt
    (fperm% hm12 : (cell64 (outPtr + 88#64) q10 ⋆ _) m12) fun m13 hm13 => ?_
  refine vkax_wp_sdiv_store64 hSDiv hwy62 hg9Pos hg9Lt
    (fperm% hm13 : (cell64 (outPtr + 96#64) q11 ⋆ _) m13) fun m14 hm14 => ?_
  refine vkax_wp_sdiv_store64 hSDiv hwz62 hg9Pos hg9Lt
    (fperm% hm14 : (cell64 (outPtr + 104#64) q12 ⋆ _) m14) fun m15 hm15 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 112 : BitVec 64) = inPtr + 112#64 from rfl]
  apply vkax_wp_load64 (hSR (fperm% hm15)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 112 : BitVec 64) = outPtr + 112#64 from rfl]
  refine vkax_wp_store64_cell
    (fperm% hm15 : (cell64 (outPtr + 112#64) q13 ⋆ _) m15) fun m16 hm16 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inPtr + 120 : BitVec 64) = inPtr + 120#64 from rfl]
  apply vkax_wp_load64 (hSR (fperm% hm16)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 120 : BitVec 64) = outPtr + 120#64 from rfl]
  refine vkax_wp_store64_cell
    (fperm% hm16 : (cell64 (outPtr + 120#64) q14 ⋆ _) m16) fun m17 hm17 => ?_
  rw [← hFsEq, ← hUxEq, ← hUyEq, ← hUzEq, ← hVxEq, ← hVyEq, ← hVzEq,
      ← hWxEq, ← hWyEq, ← hWzEq] at hm17
  exact hRet m17 (vkax_surfFrameOnlyAt_of_stores hOutRng (by fperm hm17))

/-- 8a. `brep_vkax_mat_mul_axis`: exact 3x3 matrix-vector product stored at `out3[0..2]`. -/
public theorem vkax_mat_mul_axis_wp (Γ : Env) :
    ∀ xs m Q X, vkaxMatMulAxisSpec xs m Q X →
      Func.wp Γ brep_vkax_mat_mul_axis.body xs m Q X := by
  dsimp only [brep_vkax_mat_mul_axis, vkaxMatMulAxisSpec]
  rintro ⟨matPtr, xB, yB, zB, outPtr, ⟨⟩⟩ m Q X ⟨mat, R, hMatOk, hxB, hyB, hzB, hMem, hR, hQ⟩
  dsimp only at hxB hyB hzB hMem hR hQ
  have hMR : ∀ {ms : Mem 64} {P : Mem 64 → Prop}, (P ⋆ R) ms → VkaxMat3RoAt matPtr mat ms :=
    fun h => vkax_frame_mat3 h hR
  obtain ⟨w0, w1, w2, hm0⟩ := vkax_word64Slots_3_unpack hMem
  have hMulB := vkax_mat_mul_vec_bound hMatOk hxB hyB hzB
  dsimp only [vkaxMatMulVec, vkabFrameScaleMaxI] at hMulB
  have hM0 := hMR (fperm% hm0)
  have hxEq : xB = BitVec.ofInt 64 xB.toInt := by simp
  have hyEq : yB = BitVec.ofInt 64 yB.toInt := by simp
  have hzEq : zB = BitVec.ofInt 64 zB.toInt := by simp
  have hInX : vkabInI64 (mat.m00 * xB.toInt + mat.m01 * yB.toInt + mat.m02 * zB.toInt) := by
    unfold vkabInI64; omega
  have hInY : vkabInI64 (mat.m10 * xB.toInt + mat.m11 * yB.toInt + mat.m12 * zB.toInt) := by
    unfold vkabInI64; omega
  have hInZ : vkabInI64 (mat.m20 * xB.toInt + mat.m21 * yB.toInt + mat.m22 * zB.toInt) := by
    unfold vkabInI64; omega
  delta Func.wp brep_vkax_mat_mul_axis_body
  have hRow : ∀ {mi : Mem 64} {P : Mem 64 → Prop} {w offO a0 a1 a2 : BitVec 64}
      {i0 i1 i2 io c0 c1 c2 : Int} {k : Expr Val Cont [i64]},
      (cell64 (outPtr + offO) w ⋆ P) mi →
      loadVal mi i64 (matPtr + a0) = some (BitVec.ofInt 64 c0) →
      loadVal mi i64 (matPtr + a1) = some (BitVec.ofInt 64 c1) →
      loadVal mi i64 (matPtr + a2) = some (BitVec.ofInt 64 c2) →
      BitVec.ofInt 64 i0 * 8#64 = a0 → BitVec.ofInt 64 i1 * 8#64 = a1 →
      BitVec.ofInt 64 i2 * 8#64 = a2 → BitVec.ofInt 64 io * 8#64 = offO →
      (∀ m', (cell64 (outPtr + offO)
        (BitVec.ofInt 64 (c0 * xB.toInt + c1 * yB.toInt + c2 * zB.toInt)) ⋆ P) m' →
        wp Γ Q X k m') →
      wp Γ Q X
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.imm (BitVec.ofInt 64 io), Arg.imm 8, ()) } fun po =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.var po.fst, ()) } fun p0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.imm (BitVec.ofInt 64 i0), Arg.imm 8, ()) } fun q0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var matPtr, Arg.var q0.fst, ()) } fun r0 =>
         Expr.load i64 (Arg.var r0.fst) fun v0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var v0, Arg.var xB, ()) } fun m0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.imm (BitVec.ofInt 64 i1), Arg.imm 8, ()) } fun q1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var matPtr, Arg.var q1.fst, ()) } fun r1 =>
         Expr.load i64 (Arg.var r1.fst) fun v1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var v1, Arg.var yB, ()) } fun m1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var m0.fst, Arg.var m1.fst, ()) } fun s1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.imm (BitVec.ofInt 64 i2), Arg.imm 8, ()) } fun q2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var matPtr, Arg.var q2.fst, ()) } fun r2 =>
         Expr.load i64 (Arg.var r2.fst) fun v2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var v2, Arg.var zB, ()) } fun m2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var s1.fst, Arg.var m2.fst, ()) } fun s2 =>
         Expr.store (t := i64) (Arg.var s2.fst) (Arg.var p0.fst) k) mi := by
    intro mi P w offO a0 a1 a2 i0 i1 i2 io c0 c1 c2 k hmi hl0 hl1 hl2 ha0 ha1 ha2 hao hk
    apply vkax_wp_mul64; apply vkax_wp_add64
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show BitVec.ofInt 64 i0 * 8 = a0 from ha0]; apply vkax_wp_load64 hl0
    apply vkax_wp_mul64; apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show BitVec.ofInt 64 i1 * 8 = a1 from ha1]; apply vkax_wp_load64 hl1
    apply vkax_wp_mul64; apply vkax_wp_add64
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show BitVec.ofInt 64 i2 * 8 = a2 from ha2]; apply vkax_wp_load64 hl2
    apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show BitVec.ofInt 64 io * 8 = offO from hao, hxEq, hyEq, hzEq]
    simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add]
    exact vkax_wp_store64_cell hmi hk
  refine hRow (i0 := 0) (i1 := 1) (i2 := 2) (io := 0) (offO := 0#64) (a0 := 0#64) (a1 := 8#64)
    (a2 := 16#64) (by simpa using (fperm% hm0 : (cell64 outPtr w0 ⋆ _) m))
    (by simpa using hM0.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hM0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl rfl rfl rfl fun m1 hm1 => ?_
  have hM1 := hMR (fperm% hm1)
  refine hRow (i0 := 3) (i1 := 4) (i2 := 5) (io := 1) (offO := 8#64) (a0 := 24#64) (a1 := 32#64)
    (a2 := 40#64) (fperm% hm1)
    hM1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hM1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl rfl fun m2 hm2 => ?_
  have hM2 := hMR (fperm% hm2)
  refine hRow (i0 := 6) (i1 := 7) (i2 := 8) (io := 2) (offO := 16#64) (a0 := 48#64) (a1 := 56#64)
    (a2 := 64#64) (fperm% hm2)
    hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl rfl fun m3 hm3 => ?_
  rw [show outPtr + 0#64 = outPtr by simp] at hm3
  exact hQ m3 (vkax_stepVec3_of_stores hInX hInY hInZ (by fperm hm3))

/-- 8b. `brep_vkax_xform_surf_frame`: exact surface frame `(u,v,w)` + reduced `frame_scale`. -/
public theorem vkax_xform_surf_frame_wp (Γ : Env)
    (hMul : Γ.Has "brep_vkax_mat_mul_axis" vkaxMatMulAxisSpec)
    (hGcdAbs : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec) :
    ∀ xs m Q X, vkaxXformSurfFrameSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_surf_frame.body xs m Q X := by
  dsimp only [brep_vkax_xform_surf_frame, vkaxXformSurfFrameSpec]
  rintro ⟨matPtr, ds, inPtr, outPtr, ⟨⟩⟩ m Q X ⟨mat, s, R, hMatOk, hdsEq, hSurfOk, hMem, hR, hQ⟩
  dsimp only at hdsEq hMem hR hQ
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ (let s' := vkaxXformSurf mat s
        1 ≤ s'.frameScale ∧ s'.frameScale ≤ vkabFrameScaleMax)) →
      (rc = 1#64 → (VkaxSurfFrameOnlyAt outPtr
        { vkaxXformSurf mat s with cx := 0, cy := 0, cz := 0 } ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxSurfSlot outPtr ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hMR : ∀ {ms : Mem 64} {P : Mem 64 → Prop}, (P ⋆ R) ms → VkaxMat3RoAt matPtr mat ms :=
    fun h => vkax_frame_mat3 h (fun mR hr => (hR mR hr).1)
  have hSR : ∀ {ms : Mem 64} {P : Mem 64 → Prop}, (P ⋆ R) ms → VkaxSurfRoAt inPtr s ms :=
    fun h => vkax_frame_surf h (fun mR hr => (hR mR hr).2)
  obtain ⟨w0, w1, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, hmU⟩ :=
    vkax_surfSlot_unpack hMem
  have hC0 : (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ VkaxWord64Slots (outPtr + 40#64) 3 ⋆
      VkaxWord64Slots (outPtr + 64#64) 3 ⋆ VkaxWord64Slots (outPtr + 88#64) 3 ⋆
      cell (t := i32) outPtr w0 ⋆ cell (t := i32) (outPtr + 4#64) w1 ⋆
      cell64 (outPtr + 8#64) q0 ⋆ cell64 (outPtr + 112#64) q13 ⋆
      cell64 (outPtr + 120#64) q14 ⋆ R) m := by
    have h1 := vkax_word64Slots_3_pack (p := outPtr + 16#64) (by
      rw [show outPtr + 16#64 + 8#64 = outPtr + 24#64 by rw [BitVec.add_assoc]; rfl,
          show outPtr + 16#64 + 16#64 = outPtr + 32#64 by rw [BitVec.add_assoc]; rfl]; fperm hmU)
    have h2 := vkax_word64Slots_3_pack (p := outPtr + 40#64) (by
      rw [show outPtr + 40#64 + 8#64 = outPtr + 48#64 by rw [BitVec.add_assoc]; rfl,
          show outPtr + 40#64 + 16#64 = outPtr + 56#64 by rw [BitVec.add_assoc]; rfl]; fperm h1)
    have h3 := vkax_word64Slots_3_pack (p := outPtr + 64#64) (by
      rw [show outPtr + 64#64 + 8#64 = outPtr + 72#64 by rw [BitVec.add_assoc]; rfl,
          show outPtr + 64#64 + 16#64 = outPtr + 80#64 by rw [BitVec.add_assoc]; rfl]; fperm h2)
    have h4 := vkax_word64Slots_3_pack (p := outPtr + 88#64) (by
      rw [show outPtr + 88#64 + 8#64 = outPtr + 96#64 by rw [BitVec.add_assoc]; rfl,
          show outPtr + 88#64 + 16#64 = outPtr + 104#64 by rw [BitVec.add_assoc]; rfl]; fperm h3)
    fperm h4
  have hS0 := hSR (fperm% hC0)
  have hM0 := hMR (fperm% hC0)
  have hsLo : 1 ≤ mat.s := hMatOk.1
  have hsPos : 0 < mat.s.natAbs := by omega
  have hsEq : BitVec.ofInt 64 mat.s = BitVec.ofNat 64 mat.s.natAbs := by
    rw [← vkax_bv64_ofInt_ofNat, Int.natAbs_of_nonneg (by omega)]
  have huB := vkax_mat_mul_vec_bound hMatOk hSurfOk.2.2.2.2.2.2.2.1
    hSurfOk.2.2.2.2.2.2.2.2.1 hSurfOk.2.2.2.2.2.2.2.2.2.1
  have hvB := vkax_mat_mul_vec_bound hMatOk hSurfOk.2.2.2.2.2.2.2.2.2.2.1
    hSurfOk.2.2.2.2.2.2.2.2.2.2.2.1 hSurfOk.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwB := vkax_mat_mul_vec_bound hMatOk
    hSurfOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSurfOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSurfOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [vkaxMatMulVec, vkabFrameScaleMaxI] at huB hvB hwB
  let ux : Int := mat.m00 * s.ux + mat.m01 * s.uy + mat.m02 * s.uz
  let uy : Int := mat.m10 * s.ux + mat.m11 * s.uy + mat.m12 * s.uz
  let uz : Int := mat.m20 * s.ux + mat.m21 * s.uy + mat.m22 * s.uz
  let vx0 : Int := mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz
  let vy0 : Int := mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz
  let vz0 : Int := mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz
  let vx : Int := if vkaxMatDetSign mat < 0 then -vx0 else vx0
  let vy : Int := if vkaxMatDetSign mat < 0 then -vy0 else vy0
  let vz : Int := if vkaxMatDetSign mat < 0 then -vz0 else vz0
  let wx : Int := mat.m00 * s.wx + mat.m01 * s.wy + mat.m02 * s.wz
  let wy : Int := mat.m10 * s.wx + mat.m11 * s.wy + mat.m12 * s.wz
  let wz : Int := mat.m20 * s.wx + mat.m21 * s.wy + mat.m22 * s.wz
  have hux62 : -(2 ^ 62 : Int) ≤ ux ∧ ux < 2 ^ 62 := by omega
  have huy62 : -(2 ^ 62 : Int) ≤ uy ∧ uy < 2 ^ 62 := by omega
  have huz62 : -(2 ^ 62 : Int) ≤ uz ∧ uz < 2 ^ 62 := by omega
  have hvx62 : -(2 ^ 62 : Int) ≤ vx ∧ vx < 2 ^ 62 := by dsimp only [vx]; split <;> omega
  have hvy62 : -(2 ^ 62 : Int) ≤ vy ∧ vy < 2 ^ 62 := by dsimp only [vy]; split <;> omega
  have hvz62 : -(2 ^ 62 : Int) ≤ vz ∧ vz < 2 ^ 62 := by dsimp only [vz]; split <;> omega
  have hwx62 : -(2 ^ 62 : Int) ≤ wx ∧ wx < 2 ^ 62 := by omega
  have hwy62 : -(2 ^ 62 : Int) ≤ wy ∧ wy < 2 ^ 62 := by omega
  have hwz62 : -(2 ^ 62 : Int) ≤ wz ∧ wz < 2 ^ 62 := by omega
  delta Func.wp brep_vkax_xform_surf_frame_body
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (matPtr + 72 : BitVec 64) = matPtr + 72#64 from rfl]
  apply vkax_wp_load64 hM0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAxisCall : ∀ {mi : Mem 64} {P : Mem 64 → Prop} {o0 o1 o2 : BitVec 64}
      {vxI vyI vzI : Int} {k : Tup Val [i64] → Expr Val Cont [i64]},
      vkabInI64 vxI → vkabInI64 vyI → vkabInI64 vzI →
      vkabInFrame vxI → vkabInFrame vyI → vkabInFrame vzI →
      loadVal mi i64 (inPtr + o0) = some (BitVec.ofInt 64 vxI) →
      loadVal mi i64 (inPtr + o1) = some (BitVec.ofInt 64 vyI) →
      loadVal mi i64 (inPtr + o2) = some (BitVec.ofInt 64 vzI) →
      (VkaxWord64Slots (outPtr + o0) 3 ⋆ P ⋆ R) mi →
      (∀ m', (VkaxStepVec3At (outPtr + o0)
        ⟨(vkaxMatMulVec mat vxI vyI vzI).1, (vkaxMatMulVec mat vxI vyI vzI).2.1,
         (vkaxMatMulVec mat vxI vyI vzI).2.2⟩ ⋆ P ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') →
      wp Γ Q X
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var inPtr, Arg.imm o0, ()) } fun p0 =>
         Expr.load i64 (Arg.var p0.fst) fun lx =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var inPtr, Arg.imm o1, ()) } fun p1 =>
         Expr.load i64 (Arg.var p1.fst) fun ly =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var inPtr, Arg.imm o2, ()) } fun p2 =>
         Expr.load i64 (Arg.var p2.fst) fun lz =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm o0, ()) } fun po =>
         Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkax_mat_mul_axis"
           (Arg.var matPtr, Arg.var lx, Arg.var ly, Arg.var lz, Arg.var po.fst, ()) k) mi := by
    intro mi P o0 o1 o2 vxI vyI vzI k ix iy iz fx fy fz lx ly lz hmi hk
    apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 lx
    apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 ly
    apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 lz
    apply vkax_wp_add64; dsimp only [Arg.val]
    apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, vkaxMatMulAxisSpec]
    refine ⟨mat, P ⋆ R, hMatOk, by rwa [vkax_bv64_ofInt_toInt ix],
      by rwa [vkax_bv64_ofInt_toInt iy], by rwa [vkax_bv64_ofInt_toInt iz],
      by fperm hmi, by intro mF hmF; exact hMR (fperm% hmF), fun m' hm' => ?_⟩
    rw [vkax_bv64_ofInt_toInt ix, vkax_bv64_ofInt_toInt iy, vkax_bv64_ofInt_toInt iz] at hm'
    exact hk m' (by fperm hm')
  refine hAxisCall (o0 := 40#64) (o1 := 48#64) (o2 := 56#64)
    hS0.1.2.2.2.2.2.2.1 hS0.1.2.2.2.2.2.2.2.1 hS0.1.2.2.2.2.2.2.2.2.1
    hSurfOk.2.2.2.2.2.2.2.1 hSurfOk.2.2.2.2.2.2.2.2.1 hSurfOk.2.2.2.2.2.2.2.2.2.1
    hS0.2.2.2.2.2.2.2.1 hS0.2.2.2.2.2.2.2.2.1 hS0.2.2.2.2.2.2.2.2.2.1 (by fperm hC0)
    fun m1 hm1 => ?_
  have hS1 := hSR (fperm% hm1)
  refine hAxisCall (o0 := 64#64) (o1 := 72#64) (o2 := 80#64)
    hS1.1.2.2.2.2.2.2.2.2.2.1 hS1.1.2.2.2.2.2.2.2.2.2.2.1 hS1.1.2.2.2.2.2.2.2.2.2.2.2.1
    hSurfOk.2.2.2.2.2.2.2.2.2.2.1 hSurfOk.2.2.2.2.2.2.2.2.2.2.2.1 hSurfOk.2.2.2.2.2.2.2.2.2.2.2.2.1
    hS1.2.2.2.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by fperm hm1) fun m2 hm2 => ?_
  have hS2 := hSR (fperm% hm2)
  refine hAxisCall (o0 := 88#64) (o1 := 96#64) (o2 := 104#64)
    hS2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 hS2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hS2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSurfOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSurfOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSurfOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by fperm hm2) fun m3 hm3 => ?_
  have hSlot3 : (VkaxSurfSlot outPtr ⋆ R) m3 := vkax_surfSlot_of_3vecs (by fperm hm3)
  have hF3 : VkaxHoldPost (¬ (1 ≤ (vkaxXformSurf mat s).frameScale ∧
      (vkaxXformSurf mat s).frameScale ≤ vkabFrameScaleMax) → Q (3#64, ()) m3) :=
    ⟨fun hN => hHold.val 3#64 m3 (vkax_fail3_iff hN) (fun h => absurd h (by decide))
      (fun _ => hSlot3)⟩
  obtain ⟨mU, mR1, hu1, hdj1, ⟨_, _, _, hUcells⟩, hR1⟩ :=
    sep_iff.mp (fperm% hm3 : (VkaxStepVec3At (outPtr + 40#64) _ ⋆ _) m3)
  have hm3a : (cell64 (outPtr + 40#64) (BitVec.ofInt 64 ux) ⋆
      cell64 (outPtr + 48#64) (BitVec.ofInt 64 uy) ⋆
      cell64 (outPtr + 56#64) (BitVec.ofInt 64 uz) ⋆
      VkaxStepVec3At (outPtr + 64#64) ⟨vx0, vy0, vz0⟩ ⋆
      VkaxStepVec3At (outPtr + 88#64) ⟨wx, wy, wz⟩ ⋆
      VkaxWord64Slots (outPtr + 16#64) 3 ⋆
      cell (t := i32) outPtr w0 ⋆ cell (t := i32) (outPtr + 4#64) w1 ⋆
      cell64 (outPtr + 8#64) q0 ⋆ cell64 (outPtr + 112#64) q13 ⋆
      cell64 (outPtr + 120#64) q14 ⋆ R) m3 := by
    have h := sep_iff.mpr ⟨mU, mR1, hu1, hdj1, hUcells, hR1⟩
    rw [show outPtr + 40#64 + 8#64 = outPtr + 48#64 by rw [BitVec.add_assoc]; rfl,
        show outPtr + 40#64 + 16#64 = outPtr + 56#64 by rw [BitVec.add_assoc]; rfl] at h
    fperm h
  obtain ⟨mV, mR2, hu2, hdj2, ⟨_, _, _, hVcells⟩, hR2⟩ :=
    sep_iff.mp (fperm% hm3a : (VkaxStepVec3At (outPtr + 64#64) _ ⋆ _) m3)
  have hm3b : (cell64 (outPtr + 40#64) (BitVec.ofInt 64 ux) ⋆
      cell64 (outPtr + 48#64) (BitVec.ofInt 64 uy) ⋆
      cell64 (outPtr + 56#64) (BitVec.ofInt 64 uz) ⋆
      cell64 (outPtr + 64#64) (BitVec.ofInt 64 vx0) ⋆
      cell64 (outPtr + 72#64) (BitVec.ofInt 64 vy0) ⋆
      cell64 (outPtr + 80#64) (BitVec.ofInt 64 vz0) ⋆
      VkaxStepVec3At (outPtr + 88#64) ⟨wx, wy, wz⟩ ⋆
      VkaxWord64Slots (outPtr + 16#64) 3 ⋆
      cell (t := i32) outPtr w0 ⋆ cell (t := i32) (outPtr + 4#64) w1 ⋆
      cell64 (outPtr + 8#64) q0 ⋆ cell64 (outPtr + 112#64) q13 ⋆
      cell64 (outPtr + 120#64) q14 ⋆ R) m3 := by
    have h := sep_iff.mpr ⟨mV, mR2, hu2, hdj2, hVcells, hR2⟩
    rw [show outPtr + 64#64 + 8#64 = outPtr + 72#64 by rw [BitVec.add_assoc]; rfl,
        show outPtr + 64#64 + 16#64 = outPtr + 80#64 by rw [BitVec.add_assoc]; rfl] at h
    fperm h
  obtain ⟨mW, mR3, hu3, hdj3, ⟨_, _, _, hWcells⟩, hR3⟩ :=
    sep_iff.mp (fperm% hm3b : (VkaxStepVec3At (outPtr + 88#64) _ ⋆ _) m3)
  have hm3c : (cell (t := i32) outPtr w0 ⋆ cell (t := i32) (outPtr + 4#64) w1 ⋆
      cell64 (outPtr + 8#64) q0 ⋆ VkaxWord64Slots (outPtr + 16#64) 3 ⋆
      cell64 (outPtr + 40#64) (BitVec.ofInt 64 ux) ⋆
      cell64 (outPtr + 48#64) (BitVec.ofInt 64 uy) ⋆
      cell64 (outPtr + 56#64) (BitVec.ofInt 64 uz) ⋆
      cell64 (outPtr + 64#64) (BitVec.ofInt 64 vx0) ⋆
      cell64 (outPtr + 72#64) (BitVec.ofInt 64 vy0) ⋆
      cell64 (outPtr + 80#64) (BitVec.ofInt 64 vz0) ⋆
      cell64 (outPtr + 88#64) (BitVec.ofInt 64 wx) ⋆
      cell64 (outPtr + 96#64) (BitVec.ofInt 64 wy) ⋆
      cell64 (outPtr + 104#64) (BitVec.ofInt 64 wz) ⋆
      cell64 (outPtr + 112#64) q13 ⋆ cell64 (outPtr + 120#64) q14 ⋆ R) m3 := by
    have h := sep_iff.mpr ⟨mW, mR3, hu3, hdj3, hWcells, hR3⟩
    rw [show outPtr + 88#64 + 8#64 = outPtr + 96#64 by rw [BitVec.add_assoc]; rfl,
        show outPtr + 88#64 + 16#64 = outPtr + 104#64 by rw [BitVec.add_assoc]; rfl] at h
    fperm h
  have hS3 := hSR (fperm% hm3c)
  have hLdC : ∀ {off v : BitVec 64} {P : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont [i64]},
      (cell64 (outPtr + off) v ⋆ P) m3 → wp Γ Q X (k v) m3 →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var outPtr, Arg.imm off, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) k) m3 := fun hc hk => by
    apply vkax_wp_add64; dsimp only [Arg.val]; exact vkax_wp_load64 (loadVal_cell64 hc) hk
  refine hLdC (off := 40#64) (fperm% hm3c) (hLdC (off := 48#64) (fperm% hm3c)
    (hLdC (off := 56#64) (fperm% hm3c) (hLdC (off := 64#64) (fperm% hm3c)
    (hLdC (off := 72#64) (fperm% hm3c) (hLdC (off := 80#64) (fperm% hm3c) ?_)))))
  apply wp_join_group (ts := [i64, i64, i64])
    (P := fun (pvx, pvy, pvz, ()) ml => m3 = ml ∧
      pvx = BitVec.ofInt 64 vx ∧ pvy = BitVec.ofInt 64 vy ∧ pvz = BitVec.ofInt 64 vz)
  · rintro _Jv ⟨pvx, pvy, pvz, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
    refine hLdC (off := 88#64) (fperm% hm3c) (hLdC (off := 96#64) (fperm% hm3c)
      (hLdC (off := 104#64) (fperm% hm3c) ?_))
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inPtr + 8 : BitVec 64) = inPtr + 8#64 from rfl]
    apply vkax_wp_load64 hS3.2.2.2.1; apply vkax_wp_mul64; dsimp only [Arg.val]
    let g0 : Nat := mat.s.natAbs * s.frameScale
    have hg0Pos : 0 < g0 := Nat.mul_pos hsPos (by have := hSurfOk.2.2.1; omega)
    have hg0Lt : g0 < 2 ^ 62 := by
      have h2 : s.frameScale ≤ 1024 := hSurfOk.2.2.2.1
      have h1 : mat.s.natAbs ≤ 1024 := by
        have := hMatOk.2.1; unfold vkaxMatScaleMax at this; omega
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by decide)
    have hsfsEq : BitVec.ofInt 64 mat.s * BitVec.ofNat 64 s.frameScale = BitVec.ofNat 64 g0 := by
      rw [hsEq, ← vkax_bv64_ofInt_ofNat, ← vkax_bv64_ofInt_ofNat,
          vkax_bv64_ofInt_mul, ← Int.natCast_mul, vkax_bv64_ofInt_ofNat]
    rw [hsfsEq]
    let g1 := Nat.gcd g0 ux.natAbs; let g2 := Nat.gcd g1 uy.natAbs
    let g3 := Nat.gcd g2 uz.natAbs; let g4 := Nat.gcd g3 vx.natAbs
    let g5 := Nat.gcd g4 vy.natAbs; let g6 := Nat.gcd g5 vz.natAbs
    let g7 := Nat.gcd g6 wx.natAbs; let g8 := Nat.gcd g7 wy.natAbs
    let g9 := Nat.gcd g8 wz.natAbs
    have hg1Pos : 0 < g1 := Nat.gcd_pos_of_pos_left _ hg0Pos
    have hg2Pos : 0 < g2 := Nat.gcd_pos_of_pos_left _ hg1Pos
    have hg3Pos : 0 < g3 := Nat.gcd_pos_of_pos_left _ hg2Pos
    have hg4Pos : 0 < g4 := Nat.gcd_pos_of_pos_left _ hg3Pos
    have hg5Pos : 0 < g5 := Nat.gcd_pos_of_pos_left _ hg4Pos
    have hg6Pos : 0 < g6 := Nat.gcd_pos_of_pos_left _ hg5Pos
    have hg7Pos : 0 < g7 := Nat.gcd_pos_of_pos_left _ hg6Pos
    have hg8Pos : 0 < g8 := Nat.gcd_pos_of_pos_left _ hg7Pos
    have hg9Pos : 0 < g9 := Nat.gcd_pos_of_pos_left _ hg8Pos
    have hg1Le : g1 ≤ g0 := Nat.gcd_le_left _ hg0Pos
    have hg2Le : g2 ≤ g0 := Nat.le_trans (Nat.gcd_le_left _ hg1Pos) hg1Le
    have hg3Le : g3 ≤ g0 := Nat.le_trans (Nat.gcd_le_left _ hg2Pos) hg2Le
    have hg4Le : g4 ≤ g0 := Nat.le_trans (Nat.gcd_le_left _ hg3Pos) hg3Le
    have hg5Le : g5 ≤ g0 := Nat.le_trans (Nat.gcd_le_left _ hg4Pos) hg4Le
    have hg6Le : g6 ≤ g0 := Nat.le_trans (Nat.gcd_le_left _ hg5Pos) hg5Le
    have hg7Le : g7 ≤ g0 := Nat.le_trans (Nat.gcd_le_left _ hg6Pos) hg6Le
    have hg8Le : g8 ≤ g0 := Nat.le_trans (Nat.gcd_le_left _ hg7Pos) hg7Le
    have hg9Le : g9 ≤ g0 := Nat.le_trans (Nat.gcd_le_left _ hg8Pos) hg8Le
    apply vkax_wp_gcd_abs_step hGcdAbs (by omega) hux62
    apply vkax_wp_gcd_abs_step hGcdAbs (Nat.lt_of_le_of_lt hg1Le (by omega)) huy62
    apply vkax_wp_gcd_abs_step hGcdAbs (Nat.lt_of_le_of_lt hg2Le (by omega)) huz62
    apply vkax_wp_gcd_abs_step hGcdAbs (Nat.lt_of_le_of_lt hg3Le (by omega)) hvx62
    apply vkax_wp_gcd_abs_step hGcdAbs (Nat.lt_of_le_of_lt hg4Le (by omega)) hvy62
    apply vkax_wp_gcd_abs_step hGcdAbs (Nat.lt_of_le_of_lt hg5Le (by omega)) hvz62
    apply vkax_wp_gcd_abs_step hGcdAbs (Nat.lt_of_le_of_lt hg6Le (by omega)) hwx62
    apply vkax_wp_gcd_abs_step hGcdAbs (Nat.lt_of_le_of_lt hg7Le (by omega)) hwy62
    apply vkax_wp_gcd_abs_step hGcdAbs (Nat.lt_of_le_of_lt hg8Le (by omega)) hwz62
    have hg9Ne0 : BitVec.ofNat 64 g9 ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [vkax_bv64_ofNat_toNat (Nat.lt_of_le_of_lt hg9Le (by omega)),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
    have hOfsEq : BitVec.ofNat 64 g0 / BitVec.ofNat 64 g9 = BitVec.ofNat 64 (g0 / g9) :=
      vkax_bv64_udiv_ofNat hg0Lt (Nat.lt_of_le_of_lt hg9Le (by omega))
    have hOfsLt : g0 / g9 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hFlds := vkax_xform_surf_fields_eq mat s
    dsimp only at hFlds
    have hFsEq : (vkaxXformSurf mat s).frameScale = g0 / g9 := hFlds.2.1
    refine vkax_wp_udiv64 hg9Ne0 ?_; dsimp only [Arg.val]; rw [hOfsEq]
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hEq0 => ?_, fun hNe0 => ?_⟩
    · dsimp only [Arg.val] at hEq0
      have h0 : g0 / g9 = 0 := by
        rw [decide_eq_true_iff] at hEq0
        have := congrArg BitVec.toNat hEq0
        rw [vkax_bv64_ofNat_toNat hOfsLt] at this; exact this
      exact hF3.val fun h => by have := h.1; rw [hFsEq] at this; omega
    · dsimp only [Arg.val] at hNe0
      have hOfsLo : 1 ≤ (vkaxXformSurf mat s).frameScale := by
        rw [decide_eq_false_iff_not] at hNe0
        have : g0 / g9 ≠ 0 := fun h0 => hNe0 (by rw [h0]; rfl)
        rw [hFsEq]; omega
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [wp_jnz]; refine ⟨fun hGt => ?_, fun hLe => ?_⟩
      · dsimp only [Arg.val] at hGt
        rw [BitVec.ult_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hOfsLt] at hGt
        have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
        rw [h1024] at hGt
        exact hF3.val fun h => by
          have := h.2; rw [hFsEq] at this; unfold vkabFrameScaleMax at this; omega
      · dsimp only [Arg.val] at hLe
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hOfsLt] at hLe
        have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
        rw [h1024] at hLe
        have hOfsHi : (vkaxXformSurf mat s).frameScale ≤ vkabFrameScaleMax := by
          rw [hFsEq]; unfold vkabFrameScaleMax; omega
        have hSDiv62 : ∀ {z : Int}, -(2 ^ 62 : Int) ≤ z ∧ z < 2 ^ 62 →
            vkabInI64 (vkaxSDivPos z g9) := by
          intro z hz; unfold vkaxSDivPos vkabInI64
          have h0 : (0 : Int) ≤ (z.natAbs / g9 : Nat) := Int.natCast_nonneg _
          have hd : (z.natAbs / g9 : Nat) ≤ (z.natAbs : Int) :=
            Int.ofNat_le.mpr (Nat.div_le_self _ _)
          split <;> omega
        have hOutRng : VkaxSurfInRange { vkaxXformSurf mat s with cx := 0, cy := 0, cz := 0 } := by
          have hSRng := vkax_surf_valid_ranges hSurfOk
          dsimp only [VkaxSurfInRange] at hSRng ⊢
          refine ⟨hSRng.1, hSRng.2.1, by unfold vkabFrameScaleMax at hOfsHi; omega,
            by unfold vkabInI64; omega, by unfold vkabInI64; omega, by unfold vkabInI64; omega,
            hFlds.2.2.1 ▸ hSDiv62 hux62, hFlds.2.2.2.1 ▸ hSDiv62 huy62,
            hFlds.2.2.2.2.1 ▸ hSDiv62 huz62, hFlds.2.2.2.2.2.1 ▸ hSDiv62 hvx62,
            hFlds.2.2.2.2.2.2.1 ▸ hSDiv62 hvy62, hFlds.2.2.2.2.2.2.2.1 ▸ hSDiv62 hvz62,
            hFlds.2.2.2.2.2.2.2.2.1 ▸ hSDiv62 hwx62, hFlds.2.2.2.2.2.2.2.2.2.1 ▸ hSDiv62 hwy62,
            hFlds.2.2.2.2.2.2.2.2.2.2 ▸ hSDiv62 hwz62,
            hSRng.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSRng.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        exact vkax_wp_xform_surf_frame_store hSDiv hm3c (fun mR hr => (hR mR hr).2)
          hOutRng hg9Pos (by omega)
          hux62 huy62 huz62 hvx62 hvy62 hvz62 hwx62 hwy62 hwz62
          hFsEq hFlds.2.2.1 hFlds.2.2.2.1 hFlds.2.2.2.2.1
          hFlds.2.2.2.2.2.1 hFlds.2.2.2.2.2.2.1 hFlds.2.2.2.2.2.2.2.1
          hFlds.2.2.2.2.2.2.2.2.1 hFlds.2.2.2.2.2.2.2.2.2.1 hFlds.2.2.2.2.2.2.2.2.2.2
          fun m17 hm17 =>
            hHold.val 1#64 m17 ⟨fun _ => ⟨hOfsLo, hOfsHi⟩, fun _ => rfl⟩
              (fun _ => hm17) (fun h => absurd rfl h)
  · intro _Jv _hJv
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.slt_eq_decide, hdsEq, show (0 : BitVec 64).toInt = 0 from rfl, wp_jnz]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · dsimp only [Arg.val] at hlt; rw [decide_eq_true_iff] at hlt
      apply vkax_wp_sub64; apply vkax_wp_sub64; apply vkax_wp_sub64; dsimp only [Arg.val]
      rw [wp_jump]; apply _hJv; dsimp only [vals, Arg.val]
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        (dsimp only [vx, vy, vz]; simp only [hlt, ite_true]
         rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
             vkax_bv64_ofInt_sub, Int.zero_sub])
    · dsimp only [Arg.val] at hge; rw [decide_eq_false_iff_not] at hge
      rw [wp_jump]; apply _hJv; dsimp only [vals, Arg.val]
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> (dsimp only [vx, vy, vz]; simp only [hge, ite_false])

/-- 9. **[EXPORT 2]** `brep_vkax_xform_surf`: total-correctness analytic surface rigid/mirror
transform across all 5 surface kinds (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`). -/
public theorem vkax_xform_surf_wp (Γ : Env)
    (hDet : Γ.Has "brep_vkax_mat_det_sign" vkaxMatDetSignSpec)
    (hChk : Γ.Has "brep_vkax_check_surf" vkaxCheckSurfSpec)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hFr : Γ.Has "brep_vkax_xform_surf_frame" vkaxXformSurfFrameSpec) :
    ∀ xs m Q X, vkaxXformSurfSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_surf.body xs m Q X := by
  dsimp only [brep_vkax_xform_surf, vkaxXformSurfSpec]
  rintro ⟨matPtr, inPtr, outPtr,
    ⟨⟩⟩ m Q X (⟨hNull, hQ0⟩ | ⟨mat, s, R, hMNe, hINe, hONe, hMem, hR, hQ⟩)
  · delta Func.wp brep_vkax_xform_surf_body
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun _ => hQ0, fun h1 => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun _ => hQ0, fun h2 => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun _ => hQ0, fun h3 => ?_⟩
    dsimp only [Arg.val] at h1 h2 h3; rw [decide_eq_false_iff_not] at h1 h2 h3
    rcases hNull with rfl | rfl | rfl <;> exact absurd rfl (by assumption)
  · dsimp only at hMNe hINe hONe hMem hR hQ
    have hHold : VkaxHoldPost (∀ rc m',
        (rc = 1#64 ↔ VkaxXformSurfOk mat s) →
        (rc = 1#64 → (VkaxSurfAt outPtr (vkaxXformSurf mat s) ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxSurfSlot outPtr ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : VkaxHoldPost (¬ VkaxXformSurfOk mat s → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (vkax_fail3_iff hN) (fun h => absurd h (by decide)) (fun _ =>
        hMem)⟩
    have hMatRo := vkax_frame_mat3 hMem (fun mR hr => (hR mR hr).1)
    have hSurfRo := vkax_frame_surf hMem (fun mR hr => (hR mR hr).2)
    delta Func.wp brep_vkax_xform_surf_body
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hMNe,
      fun _ => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hINe,
      fun _ => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun h => by
      dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hONe,
      fun _ => ?_⟩
    apply wp_call_of_spec; apply hDet
    dsimp only [vals, Arg.val, vkaxMatDetSignSpec]
    right; refine ⟨mat, hMNe, hMatRo, fun ds hOkD hBadD => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · dsimp only [Arg.val] at hc; rw [decide_eq_true_iff] at hc
      have hNotOk : ¬ VkaxRigidMatOk mat := fun hOk => by
        have h1 := hOkD hOk; rw [hc] at h1
        rcases (vkax_rigid_mat_det_sign hOk).1 with h | h <;> rw [h] at h1 <;> exact absurd
          h1 (by decide)
      exact hF3.val fun h => hNotOk h.1
    · dsimp only [Arg.val] at hc; rw [decide_eq_false_iff_not] at hc
      have hMatOk : VkaxRigidMatOk mat := Classical.byContradiction fun hBad =>
        hc (hBadD hBad)
      have hdsEq : ds = BitVec.ofInt 64 (vkaxMatDetSign mat) := hOkD hMatOk
      subst hdsEq
      apply wp_call_of_spec; apply hChk
      dsimp only [vals, Arg.val, vkaxCheckSurfSpec]
      right; refine ⟨s, hINe, hSurfRo, fun rc hRcIff => ?_⟩
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · dsimp only [Arg.val] at hc; rw [decide_eq_true_iff] at hc
        exact hF3.val fun h => hc (hRcIff.mpr h.2.1)
      · dsimp only [Arg.val] at hc; rw [decide_eq_false_iff_not, Classical.not_not] at hc
        have hSurfOk : VkabSurfValid s := hRcIff.mp hc
        rcases hMatRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
          l00, l01, l02, l10, l11, l12, l20, l21, l22, ls, ltx, lty, ltz⟩
        have l00' : loadVal m i64 (matPtr + 0#64 * 8) = some (BitVec.ofInt 64 mat.m00) := by
          simpa using l00
        rcases hSurfRo with ⟨_, _, _, _, lcx, lcy, lcz, _, _, _, _, _, _, _, _, _, _, _⟩
        have hsLo : 1 ≤ mat.s := hMatOk.1
        have hsHi : mat.s ≤ 2 ^ 20 := by
          have := hMatOk.2.1; unfold vkaxMatScaleMax at this; omega
        have hcB := vkax_mat_mul_vec_bound hMatOk hSurfOk.2.2.2.2.1 hSurfOk.2.2.2.2.2.1
          hSurfOk.2.2.2.2.2.2.1
        dsimp only [vkaxMatMulVec, vkabCoordBound] at hcB
        let ncx : Int := mat.m00 * s.cx + mat.m01 * s.cy + mat.m02 * s.cz
        let ncy : Int := mat.m10 * s.cx + mat.m11 * s.cy + mat.m12 * s.cz
        let ncz : Int := mat.m20 * s.cx + mat.m21 * s.cy + mat.m22 * s.cz
        have hncx62 : -(2 ^ 62 : Int) ≤ ncx ∧ ncx < 2 ^ 62 := by omega
        have hncy62 : -(2 ^ 62 : Int) ≤ ncy ∧ ncy < 2 ^ 62 := by omega
        have hncz62 : -(2 ^ 62 : Int) ≤ ncz ∧ ncz < 2 ^ 62 := by omega
        sym =>
          fsteps_nogrp; ftactic => apply vkax_wp_load64 ls
          fsteps_nogrp; ftactic => apply vkax_wp_load64 lcx
          fsteps_nogrp; ftactic => apply vkax_wp_load64 lcy
          fsteps_nogrp; ftactic => apply vkax_wp_load64 lcz
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l00'
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l01
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l02
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l10
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l11
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l12
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l20
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l21
          fsteps_nogrp; ftactic => apply vkax_wp_load64 l22
          fsteps_nogrp
          ftactic =>
            simp only [vkax_bv64_ofInt_mul, vkax_bv64_ofInt_add]
            refine vkax_wp_sdiv_exact hSDiv hncx62 hsLo hsHi rfl
              (fun hN => hF3.val fun h => hN h.2.2.1) fun hDx => ?_
            refine vkax_wp_sdiv_exact hSDiv hncy62 hsLo hsHi rfl
              (fun hN => hF3.val fun h => hN h.2.2.2.1) fun hDy => ?_
            refine vkax_wp_sdiv_exact hSDiv hncz62 hsLo hsHi rfl
              (fun hN => hF3.val fun h => hN h.2.2.2.2.1) fun hDz => ?_
            obtain ⟨hoxR, hoyR, hozR⟩ := vkax_surf_orig_in64 hMatOk hSurfOk
            have hoxV : BitVec.ofInt 64 (vkaxSDivPos ncx mat.s.natAbs) +
                BitVec.ofInt 64 mat.tx = BitVec.ofInt 64 (vkaxXformSurf mat s).cx := by
              dsimp only [vkaxXformSurf, vkaxMatMulVec]; rw [vkax_bv64_ofInt_add]
            have hoyV : BitVec.ofInt 64 (vkaxSDivPos ncy mat.s.natAbs) +
                BitVec.ofInt 64 mat.ty = BitVec.ofInt 64 (vkaxXformSurf mat s).cy := by
              dsimp only [vkaxXformSurf, vkaxMatMulVec]; rw [vkax_bv64_ofInt_add]
            have hozV : BitVec.ofInt 64 (vkaxSDivPos ncz mat.s.natAbs) +
                BitVec.ofInt 64 mat.tz = BitVec.ofInt 64 (vkaxXformSurf mat s).cz := by
              dsimp only [vkaxXformSurf, vkaxMatMulVec]; rw [vkax_bv64_ofInt_add]
            apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (matPtr + 80 : BitVec 64) = matPtr + 80#64 from rfl]
            apply vkax_wp_load64 ltx
            apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (matPtr + 88 : BitVec 64) = matPtr + 88#64 from rfl]
            apply vkax_wp_load64 lty
            apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (matPtr + 96 : BitVec 64) = matPtr + 96#64 from rfl]
            apply vkax_wp_load64 ltz
            apply vkax_wp_add64; dsimp only [Arg.val]
            rw [hoxV, hoyV, hozV]
            refine vkax_wp_shift_bound_chk (B := 16384) hoxR (by decide)
              (fun hN => hF3.val fun h => hN h.2.2.2.2.2.1) fun hoxB => ?_
            refine vkax_wp_shift_bound_chk (B := 16384) hoyR (by decide)
              (fun hN => hF3.val fun h => hN h.2.2.2.2.2.2.1) fun hoyB => ?_
            refine vkax_wp_shift_bound_chk (B := 16384) hozR (by decide)
              (fun hN => hF3.val fun h => hN h.2.2.2.2.2.2.2.1) fun hozB => ?_
            have hdsInI64 : vkabInI64 (vkaxMatDetSign mat) := by
              rcases (vkax_rigid_mat_det_sign hMatOk).1 with h | h <;>
                (rw [h]; unfold vkabInI64; omega)
            apply wp_call_of_spec; apply hFr; dsimp only [vals, Arg.val, vkaxXformSurfFrameSpec]
            refine ⟨mat, s, R, hMatOk, vkax_bv64_ofInt_toInt hdsInI64, hSurfOk, hMem, hR,
              fun frc mf hFrcIff hFrcOk hFrcBad => ?_⟩
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
            refine ⟨fun hNe => ?_, fun hEq => ?_⟩
            · dsimp only [Arg.val] at hNe; rw [decide_eq_true_iff] at hNe
              exact hHold.val frc mf
                ⟨fun h1 => absurd h1 hNe, fun hOk =>
                  absurd (hFrcIff.mpr ⟨hOk.2.2.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2.2.2⟩) hNe⟩
                (fun h1 => absurd h1 hNe) (fun _ => hFrcBad hNe)
            · dsimp only [Arg.val] at hEq; rw [decide_eq_false_iff_not, Classical.not_not] at hEq
              obtain ⟨hOfsLo, hOfsHi⟩ := hFrcIff.mp hEq
              have hOk : VkaxXformSurfOk mat s :=
                ⟨hMatOk, hSurfOk, hDx, hDy, hDz, hoxB, hoyB, hozB, hOfsLo, hOfsHi⟩
              have hFrM := hFrcOk hEq
              obtain ⟨mF, mR', hu, hdj, ⟨_, hFcells⟩, hR'⟩ := sep_iff.mp hFrM
              have hmF : (VkaxWord64Slots (outPtr + 16#64) 3 ⋆
                  cell (t := i32) outPtr (BitVec.ofNat 32 (vkaxXformSurf mat s).surfId) ⋆
                  cell (t := i32) (outPtr + 4#64) (BitVec.ofNat 32 (vkaxXformSurf mat s).kind) ⋆
                  cell64 (outPtr + 8#64) (BitVec.ofNat 64 (vkaxXformSurf mat s).frameScale) ⋆
                  cell64 (outPtr + 40#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).ux) ⋆
                  cell64 (outPtr + 48#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).uy) ⋆
                  cell64 (outPtr + 56#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).uz) ⋆
                  cell64 (outPtr + 64#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).vx) ⋆
                  cell64 (outPtr + 72#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).vy) ⋆
                  cell64 (outPtr + 80#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).vz) ⋆
                  cell64 (outPtr + 88#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).wx) ⋆
                  cell64 (outPtr + 96#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).wy) ⋆
                  cell64 (outPtr + 104#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).wz) ⋆
                  cell64 (outPtr + 112#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).r1) ⋆
                  cell64 (outPtr + 120#64) (BitVec.ofInt 64 (vkaxXformSurf mat s).r2) ⋆ R) mf := by
                have h := sep_iff.mpr ⟨mF, mR', hu, hdj, hFcells, hR'⟩; fperm h
              obtain ⟨c0, c1, c2, hmc⟩ :=
                vkax_word64Slots_3_unpack (fperm% hmF : (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ _) mf)
              rw [show outPtr + 16#64 + 8#64 = outPtr + 24#64 by rw [BitVec.add_assoc]; rfl,
                  show outPtr + 16#64 + 16#64 = outPtr + 32#64 by rw [BitVec.add_assoc]; rfl] at hmc
              apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
              refine vkax_wp_store64_cell (fperm% hmc : (cell64 (outPtr + 16#64) c0 ⋆ _) mf)
                fun m1 hm1 => ?_
              apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (outPtr + 24 : BitVec 64) = outPtr + 24#64 from rfl]
              refine vkax_wp_store64_cell (fperm% hm1 : (cell64 (outPtr + 24#64) c1 ⋆ _) m1)
                fun m2 hm2 => ?_
              apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
              refine vkax_wp_store64_cell (fperm% hm2 : (cell64 (outPtr + 32#64) c2 ⋆ _) m2)
                fun m3 hm3 => ?_
              have hOutRng := vkax_surf_valid_ranges (vkax_xform_surf_valid hOk)
              exact hHold.val 1#64 m3 ⟨fun _ => hOk, fun _ => rfl⟩
                (fun _ => vkax_surfAt_of_stores hOutRng (by fperm hm3))
                (fun h => absurd rfl h)

public theorem vkax_eq_to_frame {P R : Mem 64 → Prop} {mR0 ml : Mem 64}
    (hR0 : R mR0) (h : (P ⋆ Eq mR0) ml) : (P ⋆ R) ml :=
  vkax_sep_weaken_r' h fun _ heq => heq ▸ hR0

public theorem vkax_load_from_eq {P : Mem 64 → Prop} {mR0 ml : Mem 64} {t : Ty}
    {a : BitVec 64} {v : Val t} (h : (P ⋆ Eq mR0) ml) (hl : loadVal mR0 t a = some v) :
    loadVal ml t a = some v :=
  loadVal_frame (fperm% h : (Eq mR0 ⋆ P) ml) hl

public theorem vkax_list_take_succ_map {α β : Type} (f : α → β) (xs : List α)
    {k : Nat} (hk : k < xs.length) :
    (xs.take (k + 1)).map f = (xs.take k).map f ++ [f (xs[k]'hk)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append]; rfl

/-! ## 3. Function 10: `brep_vkax_xform_csg` (**[EXPORT 3]**) -/
private theorem vkax_in_range_prod' {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind
private theorem vkax_csg_node_out_in64 {mat : VkaxMat3Model} {inSurfs : List VkabSurfModel}
    {i : Nat} {nd : VkabCsgNodeModel}
    (hS : ∀ (j : Nat) (hj : j < inSurfs.length), VkaxXformSurfOk mat (inSurfs[j]'hj))
    (hOk : VkaxXformCsgNodeOk mat inSurfs i nd)
    (hRng : nd.op < 2 ^ 64 ∧ nd.leftIdx < 2 ^ 64 ∧ nd.rightIdx < 2 ^ 64 ∧
      nd.hasSlab < 2 ^ 64 ∧ vkabInI64 nd.zLo ∧ vkabInI64 nd.zHi) :
    let outNd := vkaxXformCsgNode mat inSurfs nd
    outNd.op < 2 ^ 64 ∧ outNd.leftIdx < 2 ^ 64 ∧ outNd.rightIdx < 2 ^ 64 ∧
    outNd.hasSlab < 2 ^ 64 ∧ vkabInI64 outNd.zLo ∧ vkabInI64 outNd.zHi := by
  dsimp only [vkaxXformCsgNode]
  by_cases hL : nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1
  · simp only [hL.1, hL.2, and_self, ite_true]
    have hV := hOk.1
    have hLt : nd.leftIdx < inSurfs.length := by
      unfold VkabCsgNodeValid at hV; simp only [hL.1, ite_true] at hV; exact hV.1
    have hS0 := hS nd.leftIdx hLt
    have hGet : inSurfs.getD nd.leftIdx default = inSurfs[nd.leftIdx]'hLt := by
      simp [List.getD_eq_getElem?_getD, hLt]
    by_cases hEq : (inSurfs.getD nd.leftIdx default).frameScale =
        (vkaxXformSurf mat (inSurfs.getD nd.leftIdx default)).frameScale
    · simp only [hEq, ite_true]; exact hRng
    · simp only [hEq, ite_false]
      have hSl := hOk.2 hL.1 hL.2 hEq
      have hLoS : -vkaxSlabBound ≤ nd.zLo ∧ nd.zLo ≤ vkaxSlabBound := hSl.1
      have hHiS : -vkaxSlabBound ≤ nd.zHi ∧ nd.zHi ≤ vkaxSlabBound := hSl.2.1
      have hFsOut : (vkaxXformSurf mat (inSurfs.getD nd.leftIdx default)).frameScale ≤ 1024 := by
        rw [hGet]; exact hS0.2.2.2.2.2.2.2.2.2
      have hFsOutB : -(1024 : Int) ≤
        ((vkaxXformSurf mat (inSurfs.getD nd.leftIdx default)).frameScale : Int) ∧
          ((vkaxXformSurf mat (inSurfs.getD nd.leftIdx default)).frameScale : Int) ≤ 1024 := by
            omega
      have hLoB := vkax_in_range_prod' hLoS hFsOutB
      have hHiB := vkax_in_range_prod' hHiS hFsOutB
      unfold vkaxSlabBound at hLoB hHiB
      have hLoD := vkax_sdiv_pos_bound
        (v := nd.zLo * ((vkaxXformSurf mat (inSurfs.getD nd.leftIdx default)).frameScale : Int))
        (d := (inSurfs.getD nd.leftIdx default).frameScale) (B := 2 ^ 62) (by omega) (by decide)
      have hHiD := vkax_sdiv_pos_bound
        (v := nd.zHi * ((vkaxXformSurf mat (inSurfs.getD nd.leftIdx default)).frameScale : Int))
        (d := (inSurfs.getD nd.leftIdx default).frameScale) (B := 2 ^ 62) (by omega) (by decide)
      exact ⟨by unfold vkabCsgLeaf; omega, hRng.2.1, hRng.2.2.1, by omega,
        by unfold vkabInI64; omega, by unfold vkabInI64; omega⟩
  · simp only [hL, ite_false]; exact hRng
private theorem vkax_csg_restore_surfs {sPtr nPtr outSolPtr : BitVec 64} {sCap nCap k : Nat}
    {surfs : List VkabSurfModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hkLen : surfs.length = k) (hkCap : k ≤ sCap)
    (h : (VkaxArrayAt 128 VkaxSurfAt sPtr surfs ⋆
          VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * k)) (sCap - k) ⋆
          VkaxArraySlots 8 nPtr nCap ⋆ VkaxWord64Slots outSolPtr 4 ⋆ R) m) :
    (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ R) m := by
  have h1 : (VkaxSurfSlots sPtr k ⋆
      (VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * k)) (sCap - k) ⋆
       VkaxArraySlots 8 nPtr nCap ⋆ VkaxWord64Slots outSolPtr 4 ⋆ R)) m := by
    have h0 := vkax_sep_weaken_l' (fperm% h : (VkaxArrayAt 128 VkaxSurfAt sPtr surfs ⋆ _) m)
      fun _ hs => hkLen ▸ vkax_arrayAt_to_surfSlots hs
    fperm h0
  have h2 := vkax_sep_weaken_l'
    (fperm% h1 : ((VkaxSurfSlots sPtr k ⋆
      VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * k)) (sCap - k)) ⋆ _) m)
    fun _ hs => by
      have hj := vkax_surfSlots_join sPtr k (sCap - k) hs
      rwa [Nat.add_sub_of_le hkCap] at hj
  unfold VkaxCsgOutSlots; fperm h2
private theorem vkax_csg_restore_all {sPtr nPtr outSolPtr : BitVec 64} {sCap nCap ns k : Nat}
    {surfs : List VkabSurfModel} {nodes : List VkabCsgNodeModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hnsLen : surfs.length = ns) (hnsCap : ns ≤ sCap)
    (hkLen : nodes.length = k) (hkCap : k ≤ nCap)
    (h : (VkaxArrayAt 128 VkaxSurfAt sPtr surfs ⋆
          VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * ns)) (sCap - ns) ⋆
          VkaxArrayAt 64 VkaxCsgNodeAt nPtr nodes ⋆
          VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * k)) (nCap - k) ⋆
          VkaxWord64Slots outSolPtr 4 ⋆ R) m) :
    (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ R) m := by
  have h1 := vkax_sep_weaken_l' (fperm% h : (VkaxArrayAt 64 VkaxCsgNodeAt nPtr nodes ⋆ _) m)
    fun _ hn =>
      hkLen ▸ vkax_arrayAt_to_arraySlots (words := 8) (fun _ _ _ => vkax_csgNodeAt_to_slots) hn
  have h2 := vkax_sep_weaken_l'
    (fperm% h1 : ((VkaxArraySlots 8 nPtr k ⋆
      VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * k)) (nCap - k)) ⋆ _) m)
    fun _ hn => by
      have hj := vkax_arraySlots_join 8 nPtr k (nCap - k) hn
      rwa [Nat.add_sub_of_le hkCap] at hj
  exact vkax_csg_restore_surfs hnsLen hnsCap (by fperm h2)
private theorem vkax_wp_csg_check_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR0 : Mem 64} {P : Mem 64 → Prop} {inSolPtr outPtr : BitVec 64}
    {ns nn sCap nCap : Nat} {k : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hMem : (P ⋆ Eq mR0) m)
    (hnsLt : ns < 2 ^ 56) (hnnLt : nn < 2 ^ 57)
    (hsCapLt : sCap < 2 ^ 56) (hnCapLt : nCap < 2 ^ 57)
    (linNS0 : loadVal mR0 i64 (inSolPtr + 8#64) = some (BitVec.ofNat 64 ns))
    (linNN0 : loadVal mR0 i64 (inSolPtr + 24#64) = some (BitVec.ofNat 64 nn))
    (loSC0 : loadVal mR0 i64 (outPtr + 8#64) = some (BitVec.ofNat 64 sCap))
    (loNC0 : loadVal mR0 i64 (outPtr + 24#64) = some (BitVec.ofNat 64 nCap))
    (hF3ns0 : ns = 0 → Q (3#64, ()) m)
    (hF3nsM : vkabMaxCount < ns → Q (3#64, ()) m)
    (hF3nn0 : nn = 0 → Q (3#64, ()) m)
    (hF3nnM : vkabMaxNodes < nn → Q (3#64, ()) m)
    (hF5s : sCap < ns → Q (5#64, ()) m)
    (hF5n : nCap < nn → Q (5#64, ()) m)
    (hk : 0 < ns → ns ≤ vkabMaxCount → 0 < nn → nn ≤ vkabMaxNodes →
      ns ≤ sCap → nn ≤ nCap →
      wp Γ Q X (k (BitVec.ofNat 64 ns) (BitVec.ofNat 64 nn)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inSolPtr, Arg.imm 8, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun vns =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inSolPtr, Arg.imm 24, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun vnn =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var vns, Arg.imm 0, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                    args := (Arg.var vns, Arg.imm 16384, ()) } fun c =>
        Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var vnn, Arg.imm 0, ()) } fun c =>
         Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var vnn, Arg.imm 256, ()) } fun c =>
          Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var outPtr, Arg.imm 8, ()) } fun p =>
           Expr.load i64 (Arg.var p.fst) fun vsc =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                       args := (Arg.var vns, Arg.var vsc, ()) } fun c =>
           Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 5, ()))
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 24, ()) } fun p =>
            Expr.load i64 (Arg.var p.fst) fun vnc =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                        args := (Arg.var vnn, Arg.var vnc, ()) } fun c =>
            Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 5, ())) (k vns vnn))))))) m := by
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inSolPtr + 8 : BitVec 64) = inSolPtr + 8#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem linNS0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (inSolPtr + 24 : BitVec 64) = inSolPtr + 24#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq hMem linNN0)
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun h0 => ?_, fun hNe => ?_⟩
  · dsimp only [Arg.val] at h0; rw [decide_eq_true_iff] at h0
    have := congrArg BitVec.toNat h0
    rw [vkax_bv64_ofNat_toNat (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
    exact hF3ns0 this
  · dsimp only [Arg.val] at hNe; rw [decide_eq_false_iff_not] at hNe
    have hnsPos : 0 < ns := by have : ns ≠ 0 := fun e => hNe (by rw [e]; rfl); omega
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
        show (16384 : BitVec 64).toNat = 16384 from rfl, wp_jnz]
    refine ⟨fun hGt => ?_, fun hLe => ?_⟩
    · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt
      exact hF3nsM (by unfold vkabMaxCount; omega)
    · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe
      have hnsMax : ns ≤ vkabMaxCount := by unfold vkabMaxCount; omega
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [wp_jnz]; refine ⟨fun h0 => ?_, fun hNe => ?_⟩
      · dsimp only [Arg.val] at h0; rw [decide_eq_true_iff] at h0
        have := congrArg BitVec.toNat h0
        rw [vkax_bv64_ofNat_toNat (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
        exact hF3nn0 this
      · dsimp only [Arg.val] at hNe; rw [decide_eq_false_iff_not] at hNe
        have hnnPos : 0 < nn := by have : nn ≠ 0 := fun e => hNe (by rw [e]; rfl); omega
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
            show (256 : BitVec 64).toNat = 256 from rfl, wp_jnz]
        refine ⟨fun hGt => ?_, fun hLe => ?_⟩
        · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt
          exact hF3nnM (by unfold vkabMaxNodes; omega)
        · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe
          have hnnMax : nn ≤ vkabMaxNodes := by unfold vkabMaxNodes; omega
          apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (outPtr + 8 : BitVec 64) = outPtr + 8#64 from rfl]
          apply vkax_wp_load64 (vkax_load_from_eq hMem loSC0)
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
              vkax_bv64_ofNat_toNat (by omega), wp_jnz]
          refine ⟨fun hGt => ?_, fun hLe => ?_⟩
          · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt; exact hF5s hGt
          · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe
            have hnsCap : ns ≤ sCap := by omega
            apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (outPtr + 24 : BitVec 64) = outPtr + 24#64 from rfl]
            apply vkax_wp_load64 (vkax_load_from_eq hMem loNC0)
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat (by omega),
                vkax_bv64_ofNat_toNat (by omega), wp_jnz]
            refine ⟨fun hGt => ?_, fun hLe => ?_⟩
            · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt; exact hF5n hGt
            · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe
              exact hk hnsPos hnsMax hnnPos hnnMax hnsCap (by omega)
private theorem vkax_wp_store_csg_node {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR0 : Mem 64} {outPtr nPtr k : BitVec 64} {nd outNd : VkabCsgNodeModel}
    {P : Mem 64 → Prop} {kont : Expr Val Cont [i64]}
    (hkMul : k * 64#64 = BitVec.ofNat 64 (64 * k.toNat))
    (hOutRng : outNd.op < 2 ^ 64 ∧ outNd.leftIdx < 2 ^ 64 ∧ outNd.rightIdx < 2 ^ 64 ∧
      outNd.hasSlab < 2 ^ 64 ∧ vkabInI64 outNd.zLo ∧ vkabInI64 outNd.zHi)
    (hOutFlds : outNd.op = nd.op ∧ outNd.leftIdx = nd.leftIdx ∧
      outNd.rightIdx = nd.rightIdx ∧ outNd.hasSlab = nd.hasSlab)
    (hMem : (VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * k.toNat)) 8 ⋆ P ⋆ Eq mR0) m)
    (loNP0 : loadVal mR0 i64 (outPtr + 16#64) = some nPtr)
    (hk : ∀ m', (VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * k.toNat)) outNd ⋆ P ⋆ Eq mR0) m' →
      wp Γ Q X kont m') :
    let stepN (off : BitVec 64) (val : Arg Val i64) (nxt : Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var k, Arg.imm 64, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.fst, Arg.imm off, ()) } fun p =>
      Expr.store val (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var k, Arg.imm 64, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nd.op)) (Arg.var p.fst)
       (stepN 8 (Arg.var (BitVec.ofNat 64 nd.leftIdx))
        (stepN 16 (Arg.var (BitVec.ofNat 64 nd.rightIdx))
         (stepN 24 (Arg.var (BitVec.ofNat 64 nd.hasSlab))
          (stepN 32 (Arg.var (BitVec.ofInt 64 outNd.zLo))
           (stepN 40 (Arg.var (BitVec.ofInt 64 outNd.zHi))
            (stepN 48 (Arg.imm 0) (stepN 56 (Arg.imm 0) kont)))))))) m := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmC⟩ :=
    vkax_word64Slots_8_unpack
      (fperm% hMem : (VkaxWord64Slots (nPtr + BitVec.ofNat 64 (64 * k.toNat)) 8 ⋆
        (P ⋆ Eq mR0)) m)
  let bp := nPtr + BitVec.ofNat 64 (64 * k.toNat)
  have hkMul' : k * 64 = BitVec.ofNat 64 (64 * k.toNat) := hkMul
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmC) loNP0)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]; rw [hkMul']
  refine vkax_wp_store64_cell (fperm% hmC : (cell64 bp w0 ⋆ _) m) fun m1 hm1 => ?_
  have hStep : ∀ {off oldV : BitVec 64} {vArg : Arg Val i64} {Q1 : Mem 64 → Prop} {mc : Mem 64}
      {kc : Expr Val Cont [i64]},
      (cell64 (bp + off) oldV ⋆ Q1 ⋆ Eq mR0) mc →
      (∀ mc', (cell64 (bp + off) vArg.val ⋆ Q1 ⋆ Eq mR0) mc' → wp Γ Q X kc mc') →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var k, Arg.imm 64, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.fst, Arg.imm off, ()) } fun p =>
        Expr.store vArg (Arg.var p.fst) kc) mc := by
    intro off oldV vArg Q1 mc kc hmc hkc
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmc) loNP0)
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]; rw [hkMul']
    rw [wp_store]
    change storeOk mc i64 (bp + off) ∧ wp Γ Q X kc (storeMem mc i64 (bp + off) vArg.val)
    obtain ⟨st, hmc'⟩ := store_cell64 vArg.val
      (fperm% hmc : (cell64 (bp + off) oldV ⋆ (Q1 ⋆ Eq mR0)) mc)
    exact ⟨st, hkc _ (by fperm hmc')⟩
  refine hStep (fperm% hm1) fun m2 hm2 => ?_
  refine hStep (fperm% hm2) fun m3 hm3 => ?_
  refine hStep (fperm% hm3) fun m4 hm4 => ?_
  refine hStep (fperm% hm4) fun m5 hm5 => ?_
  refine hStep (fperm% hm5) fun m6 hm6 => ?_
  refine hStep (fperm% hm6) fun m7 hm7 => ?_
  refine hStep (fperm% hm7) fun m8 hm8 => ?_
  dsimp only [Arg.val] at hm8
  rw [← hOutFlds.1, ← hOutFlds.2.1, ← hOutFlds.2.2.1, ← hOutFlds.2.2.2] at hm8
  have hmNode := vkax_csgNodeAt_of_stores hOutRng.1 hOutRng.2.1 hOutRng.2.2.1
    hOutRng.2.2.2.1 hOutRng.2.2.2.2.1 hOutRng.2.2.2.2.2 (by fperm hm8)
  exact hk m8 (by fperm hmNode)

private def vkaxCsgScaleSlabExpr (fsIn fsOut zlo zhi : BitVec 64)
    (k : Tup Val [i64, i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Jf =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
              args := (Arg.var fsIn, Arg.var fsOut, ()) } fun c0 =>
  Expr.jnz (Arg.var c0.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var zlo, Arg.imm (BitVec.ofNat 64 281474976710656), ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                 args := (Arg.var p.fst,
                          Arg.imm (BitVec.ofNat 64 (2 * 281474976710656)), ()) } fun c =>
     Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
     (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var zhi, Arg.imm (BitVec.ofNat 64 281474976710656), ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                  args := (Arg.var p.fst,
                           Arg.imm (BitVec.ofNat 64 (2 * 281474976710656)), ()) } fun c =>
      Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var zlo, Arg.var fsOut, ()) } fun nlo =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var zhi, Arg.var fsOut, ()) } fun nhi =>
       Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
         (Arg.var nlo.fst, Arg.var fsIn, ()) fun qlo =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var qlo.fst, Arg.var fsIn, ()) } fun mlo =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var mlo.fst, Arg.var nlo.fst, ()) } fun clo =>
       Expr.jnz (Arg.var clo.fst) (Expr.ret (Arg.imm 3, ()))
       (Expr.call "brep_vkax_sdiv_pos" (as := [i64, i64]) (bs := [i64])
          (Arg.var nhi.fst, Arg.var fsIn, ()) fun qhi =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var qhi.fst, Arg.var fsIn, ()) } fun mhi =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var mhi.fst, Arg.var nhi.fst, ()) } fun chi =>
        Expr.jnz (Arg.var chi.fst) (Expr.ret (Arg.imm 3, ()))
        (Expr.jump Jf.fst (Arg.var qlo.fst, Arg.var qhi.fst, ()))))))
    (Expr.jump Jf.fst (Arg.var zlo, Arg.var zhi, ()))
private theorem vkax_wp_csg_scale_slab {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mat : VkaxMat3Model} {inSurfs : List VkabSurfModel} {kIdx : Nat} {nd : VkabCsgNodeModel}
    {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hop0 : nd.op = vkabCsgLeaf) (hsl1 : nd.hasSlab = 1)
    (hlLt : nd.leftIdx < inSurfs.length)
    (hloR : vkabInI64 nd.zLo) (hhiR : vkabInI64 nd.zHi)
    (hNdValid : VkabCsgNodeValid inSurfs.length kIdx nd)
    (hS0Ok : VkaxXformSurfOk mat (inSurfs[nd.leftIdx]'hlLt))
    (hF3k : ¬ VkaxXformCsgNodeOk mat inSurfs kIdx nd → Q (3#64, ()) m)
    (hk : VkaxXformCsgNodeOk mat inSurfs kIdx nd →
      let outNd := vkaxXformCsgNode mat inSurfs nd
      wp Γ Q X (k (BitVec.ofInt 64 outNd.zLo, BitVec.ofInt 64 outNd.zHi, ())) m) :
    let fsIn := (inSurfs[nd.leftIdx]'hlLt).frameScale
    let fsOut := (vkaxXformSurf mat (inSurfs[nd.leftIdx]'hlLt)).frameScale
    wp Γ Q X (vkaxCsgScaleSlabExpr (BitVec.ofNat 64 fsIn) (BitVec.ofNat 64 fsOut)
      (BitVec.ofInt 64 nd.zLo) (BitVec.ofInt 64 nd.zHi) k) m := by
  let fsIn := (inSurfs[nd.leftIdx]'hlLt).frameScale
  let fsOut := (vkaxXformSurf mat (inSurfs[nd.leftIdx]'hlLt)).frameScale
  let outNd := vkaxXformCsgNode mat inSurfs nd
  have hGet : inSurfs.getD nd.leftIdx default = inSurfs[nd.leftIdx]'hlLt := by
    simp [List.getD_eq_getElem?_getD, hlLt]
  have hFsInLo : 1 ≤ fsIn := hS0Ok.2.1.2.2.1
  have hFsInHi : fsIn ≤ 1024 := hS0Ok.2.1.2.2.2.1
  have hFsOutHi : fsOut ≤ 1024 := hS0Ok.2.2.2.2.2.2.2.2.2
  dsimp only [vkaxCsgScaleSlabExpr]
  apply wp_join_group (ts := [i64, i64])
    (P := fun (zlo', zhi', ()) mJ => m = mJ ∧
      VkaxXformCsgNodeOk mat inSurfs kIdx nd ∧
      zlo' = BitVec.ofInt 64 outNd.zLo ∧ zhi' = BitVec.ofInt 64 outNd.zHi)
  · rintro _Jf ⟨zlo', zhi', ⟨⟩⟩ _ ⟨rfl, hNdOk, rfl, rfl⟩; exact hk hNdOk
  · intro _Jf _hJf
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hNeFsB => ?_, fun hEqFsB => ?_⟩
    · dsimp only [Arg.val] at hNeFsB; rw [decide_eq_true_iff] at hNeFsB
      have hNeFs : (inSurfs.getD nd.leftIdx default).frameScale ≠
          (vkaxXformSurf mat (inSurfs.getD nd.leftIdx default)).frameScale := by
        rw [hGet]; intro heq; exact hNeFsB (congrArg (BitVec.ofNat 64) heq)
      refine vkax_wp_shift_bound_chk (B := 281474976710656) hloR (by decide)
        (fun hN => hF3k fun h => hN (h.2 hop0 hsl1 hNeFs).1) fun hLoIn => ?_
      refine vkax_wp_shift_bound_chk (B := 281474976710656) hhiR (by decide)
        (fun hN => hF3k fun h => hN (h.2 hop0 hsl1 hNeFs).2.1) fun hHiIn => ?_
      have hFsOutB : -(1024 : Int) ≤ (fsOut : Int) ∧ (fsOut : Int) ≤ 1024 := by omega
      have hNloB := vkax_in_range_prod' (A := vkaxSlabBound) hLoIn hFsOutB
      have hNhiB := vkax_in_range_prod' (A := vkaxSlabBound) hHiIn hFsOutB
      unfold vkaxSlabBound at hNloB hNhiB
      have hNlo62 : -(2 ^ 62 : Int) ≤ nd.zLo * (fsOut : Int) ∧
          nd.zLo * (fsOut : Int) < 2 ^ 62 := by omega
      have hNhi62 : -(2 ^ 62 : Int) ≤ nd.zHi * (fsOut : Int) ∧
          nd.zHi * (fsOut : Int) < 2 ^ 62 := by omega
      have hFsInCast : BitVec.ofNat 64 fsIn = BitVec.ofInt 64 (fsIn : Int) := rfl
      have hFsOutCast : BitVec.ofNat 64 fsOut = BitVec.ofInt 64 (fsOut : Int) := rfl
      apply vkax_wp_mul64; apply vkax_wp_mul64; dsimp only [Arg.val]
      rw [hFsOutCast, vkax_bv64_ofInt_mul, vkax_bv64_ofInt_mul]
      refine vkax_wp_sdiv_exact hSDiv hNlo62 (s := (fsIn : Int)) (by omega) (by omega) hFsInCast
        (fun hN => hF3k fun h => by
          have hD := (h.2 hop0 hsl1 hNeFs).2.2.1; rw [hGet] at hD; exact hN hD) fun hDlo => ?_
      refine vkax_wp_sdiv_exact hSDiv hNhi62 (s := (fsIn : Int)) (by omega) (by omega) hFsInCast
        (fun hN => hF3k fun h => by
          have hD := (h.2 hop0 hsl1 hNeFs).2.2.2; rw [hGet] at hD; exact hN hD) fun hDhi => ?_
      have hNdOk : VkaxXformCsgNodeOk mat inSurfs kIdx nd :=
        ⟨hNdValid, fun _ _ _ => by rw [hGet]; exact ⟨hLoIn, hHiIn, hDlo, hDhi⟩⟩
      rw [wp_jump]; apply _hJf; dsimp only [vals, Arg.val]
      refine ⟨rfl, hNdOk, ?_, ?_⟩ <;>
        (dsimp only [outNd, vkaxXformCsgNode]
         simp only [hop0, hsl1, and_self, ite_true, hNeFs, ite_false]
         dsimp only [fsIn, fsOut]; rw [hGet]; rfl)
    · dsimp only [Arg.val] at hEqFsB; rw [decide_eq_false_iff_not, Classical.not_not] at hEqFsB
      have hEqFs : (inSurfs.getD nd.leftIdx default).frameScale =
          (vkaxXformSurf mat (inSurfs.getD nd.leftIdx default)).frameScale := by
        have := congrArg BitVec.toNat hEqFsB
        rw [vkax_bv64_ofNat_toNat (by omega), vkax_bv64_ofNat_toNat (by omega)] at this
        rw [hGet]; exact this
      have hNdOk : VkaxXformCsgNodeOk mat inSurfs kIdx nd :=
        ⟨hNdValid, fun _ _ hne => absurd hEqFs hne⟩
      rw [wp_jump]; apply _hJf; dsimp only [vals, Arg.val]
      refine ⟨rfl, hNdOk, ?_, ?_⟩ <;>
        (dsimp only [outNd, vkaxXformCsgNode]
         simp only [hop0, hsl1, and_self, ite_true, hEqFs, ite_true])
private theorem vkax_wp_csg_check_leaf {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR0 : Mem 64} {inSolPtr inSPtr outPtr sPtr : BitVec 64}
    {mat : VkaxMat3Model} {inSurfs : List VkabSurfModel} {kIdx : Nat} {nd : VkabCsgNodeModel}
    {P : Mem 64 → Prop} {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec)
    (hop0 : nd.op = vkabCsgLeaf)
    (hnsLt : inSurfs.length < 2 ^ 56) (hnsMax : inSurfs.length ≤ vkabMaxCount)
    (hl64 : nd.leftIdx < 2 ^ 64) (hr64 : nd.rightIdx < 2 ^ 64) (hh64 : nd.hasSlab < 2 ^ 64)
    (hloR : vkabInI64 nd.zLo) (hhiR : vkabInI64 nd.zHi)
    (hAllSurfs : ∀ (j : Nat) (hj : j < inSurfs.length), VkaxXformSurfOk mat (inSurfs[j]'hj))
    (hMem : (VkaxArrayAt 128 VkaxSurfAt sPtr (inSurfs.map (vkaxXformSurf mat)) ⋆ P ⋆ Eq mR0) m)
    (linSP0 : loadVal mR0 i64 inSolPtr = some inSPtr)
    (loSP0 : loadVal mR0 i64 outPtr = some sPtr)
    (hinSurfs0 : ∀ (j : Nat) (hj : j < inSurfs.length),
      loadVal mR0 i64 (inSPtr + BitVec.ofNat 64 (128 * j) + 8#64) =
        some (BitVec.ofNat 64 (inSurfs[j]'hj).frameScale))
    (hF3k : ¬ VkaxXformCsgNodeOk mat inSurfs kIdx nd → Q (3#64, ()) m)
    (hk : VkaxXformCsgNodeOk mat inSurfs kIdx nd →
      let outNd := vkaxXformCsgNode mat inSurfs nd
      wp Γ Q X (k (BitVec.ofInt 64 outNd.zLo, BitVec.ofInt 64 outNd.zHi, ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 nd.leftIdx),
                            Arg.var (BitVec.ofNat 64 inSurfs.length), ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofNat 64 nd.rightIdx), Arg.imm 1, ()) } fun c =>
        Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                     args := (Arg.var (BitVec.ofNat 64 nd.hasSlab), Arg.imm 1, ()) } fun c =>
         Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
         (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var (BitVec.ofNat 64 nd.hasSlab), Arg.imm 1, ()) } fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sge i64 Ty.bool rfl,
                         args := (Arg.var (BitVec.ofInt 64 nd.zLo),
                                  Arg.var (BitVec.ofInt 64 nd.zHi), ()) } fun c =>
             Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
             (Expr.load i64 (Arg.var inSolPtr) fun inSP =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var (BitVec.ofNat 64 nd.leftIdx),
                                   Arg.imm 128, ()) } fun m1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var inSP, Arg.var m1.fst, ()) } fun p1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p1.fst, Arg.imm 8, ()) } fun p2 =>
              Expr.load i64 (Arg.var p2.fst) fun fsIn =>
              Expr.load i64 (Arg.var outPtr) fun outSP =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var (BitVec.ofNat 64 nd.leftIdx),
                                   Arg.imm 128, ()) } fun m2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outSP, Arg.var m2.fst, ()) } fun p3 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p3.fst, Arg.imm 8, ()) } fun p4 =>
              Expr.load i64 (Arg.var p4.fst) fun fsOut =>
              vkaxCsgScaleSlabExpr fsIn fsOut (BitVec.ofInt 64 nd.zLo) (BitVec.ofInt 64 nd.zHi)
                (fun p => Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))))
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 nd.zLo),
                               Arg.var (BitVec.ofInt 64 nd.zHi), ())))))) m := by
  let outNd := vkaxXformCsgNode mat inSurfs nd
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hl64,
      vkax_bv64_ofNat_toNat (by omega), wp_jnz]
  refine ⟨fun hLge => ?_, fun hLlt => ?_⟩
  · dsimp only [Arg.val] at hLge; rw [decide_eq_true_iff] at hLge
    exact hF3k fun h => by
      have hV := h.1; unfold VkabCsgNodeValid at hV
      rw [hop0] at hV; simp only [ite_true] at hV; omega
  · dsimp only [Arg.val] at hLlt; rw [decide_eq_false_iff_not] at hLlt
    have hlLt : nd.leftIdx < inSurfs.length := by omega
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hr64,
        show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
    refine ⟨fun hRgt => ?_, fun hRle => ?_⟩
    · dsimp only [Arg.val] at hRgt; rw [decide_eq_true_iff] at hRgt
      exact hF3k fun h => by
        have hV := h.1; unfold VkabCsgNodeValid at hV
        rw [hop0] at hV; simp only [ite_true] at hV; omega
    · dsimp only [Arg.val] at hRle; rw [decide_eq_false_iff_not] at hRle
      have hrLe : nd.rightIdx ≤ 1 := by omega
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hh64,
          show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
      refine ⟨fun hHgt => ?_, fun hHle => ?_⟩
      · dsimp only [Arg.val] at hHgt; rw [decide_eq_true_iff] at hHgt
        exact hF3k fun h => by
          have hV := h.1; unfold VkabCsgNodeValid at hV
          rw [hop0] at hV; simp only [ite_true] at hV; omega
      · dsimp only [Arg.val] at hHle; rw [decide_eq_false_iff_not] at hHle
        have hhLe : nd.hasSlab ≤ 1 := by omega
        apply wp_join_group (ts := [i64, i64])
          (P := fun (zlo', zhi', ()) mJ => m = mJ ∧
            VkaxXformCsgNodeOk mat inSurfs kIdx nd ∧
            zlo' = BitVec.ofInt 64 outNd.zLo ∧ zhi' = BitVec.ofInt 64 outNd.zHi)
        · rintro _Js ⟨zlo', zhi', ⟨⟩⟩ _ ⟨rfl, hNdOk, rfl, rfl⟩; exact hk hNdOk
        · intro _Js _hJs
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [wp_jnz]; refine ⟨fun hSl1 => ?_, fun hSl0 => ?_⟩
          · dsimp only [Arg.val] at hSl1; rw [decide_eq_true_iff] at hSl1
            have hsl1 : nd.hasSlab = 1 := by
              have := congrArg BitVec.toNat hSl1
              rw [vkax_bv64_ofNat_toNat hh64] at this; exact this
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            rw [BitVec.sle_eq_decide, vkax_bv64_ofInt_toInt hloR,
                vkax_bv64_ofInt_toInt hhiR, wp_jnz]
            refine ⟨fun hGe => ?_, fun hLt => ?_⟩
            · dsimp only [Arg.val] at hGe; rw [decide_eq_true_iff] at hGe
              exact hF3k fun h => by
                have hV := h.1; unfold VkabCsgNodeValid at hV
                rw [hop0] at hV; simp only [ite_true] at hV
                have := (hV.2.2.2 hsl1).2.2; omega
            · dsimp only [Arg.val] at hLt; rw [decide_eq_false_iff_not] at hLt
              have hZlt : nd.zLo < nd.zHi := Int.lt_of_not_ge hLt
              have hNdValid : VkabCsgNodeValid inSurfs.length kIdx nd := by
                unfold VkabCsgNodeValid; rw [hop0]; simp only [ite_true]
                exact ⟨hlLt, hrLe, hhLe, fun _ => ⟨hloR, hhiR, hZlt⟩⟩
              have hlMul : BitVec.ofNat 64 nd.leftIdx * 128#64 =
                  BitVec.ofNat 64 (128 * nd.leftIdx) :=
                vkax_bv64_mul_stride_eq (by unfold vkabMaxCount at hnsMax; omega) (by decide)
              have lOutFs : loadVal m i64 (sPtr + BitVec.ofNat 64 (128 * nd.leftIdx) + 8#64) =
                  some (BitVec.ofNat 64
                    (vkaxXformSurf mat (inSurfs[nd.leftIdx]'hlLt)).frameScale) := by
                have h0 := vkax_arrayAt_get_surf_fs (i := nd.leftIdx)
                  (by simp [hlLt]) (fperm% hMem : (VkaxArrayAt 128 VkaxSurfAt sPtr _ ⋆ _) m)
                simpa [List.getElem_map] using h0
              apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem) linSP0)
              apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show BitVec.ofNat 64 nd.leftIdx * 128 =
                    BitVec.ofNat 64 (128 * nd.leftIdx) from hlMul,
                  show (inSPtr + BitVec.ofNat 64 (128 * nd.leftIdx) + 8 : BitVec 64) =
                    inSPtr + BitVec.ofNat 64 (128 * nd.leftIdx) + 8#64 from rfl]
              apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem) (hinSurfs0 nd.leftIdx hlLt))
              apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem) loSP0)
              apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show BitVec.ofNat 64 nd.leftIdx * 128 =
                    BitVec.ofNat 64 (128 * nd.leftIdx) from hlMul,
                  show (sPtr + BitVec.ofNat 64 (128 * nd.leftIdx) + 8 : BitVec 64) =
                    sPtr + BitVec.ofNat 64 (128 * nd.leftIdx) + 8#64 from rfl]
              apply vkax_wp_load64 lOutFs
              exact vkax_wp_csg_scale_slab hSDiv hop0 hsl1 hlLt hloR hhiR hNdValid
                (hAllSurfs nd.leftIdx hlLt) hF3k fun hNdOk => by
                  rw [wp_jump]; exact _hJs _ m ⟨rfl, hNdOk, rfl, rfl⟩
          · dsimp only [Arg.val] at hSl0; rw [decide_eq_false_iff_not] at hSl0
            have hsl0 : nd.hasSlab ≠ 1 := fun h1 => hSl0 (by rw [h1]; rfl)
            have hNdValid : VkabCsgNodeValid inSurfs.length kIdx nd := by
              unfold VkabCsgNodeValid; rw [hop0]; simp only [ite_true]
              exact ⟨hlLt, hrLe, hhLe, fun h1 => absurd h1 hsl0⟩
            have hNdOk : VkaxXformCsgNodeOk mat inSurfs kIdx nd :=
              ⟨hNdValid, fun _ h1 _ => absurd h1 hsl0⟩
            rw [wp_jump]; apply _hJs; dsimp only [vals, Arg.val]
            refine ⟨rfl, hNdOk, ?_, ?_⟩ <;>
              (dsimp only [outNd, vkaxXformCsgNode]; simp only [hsl0, and_false, ite_false])
private theorem vkax_wp_csg_check_nonleaf {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mat : VkaxMat3Model} {inSurfs : List VkabSurfModel} {kBv : BitVec 64} {nd : VkabCsgNodeModel}
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hNeL : nd.op ≠ vkabCsgLeaf)
    (hop64 : nd.op < 2 ^ 64) (hl64 : nd.leftIdx < 2 ^ 64) (hr64 : nd.rightIdx < 2 ^ 64)
    (hF3k : ¬ VkaxXformCsgNodeOk mat inSurfs kBv.toNat nd → Q (3#64, ()) m)
    (hk : VkaxXformCsgNodeOk mat inSurfs kBv.toNat nd → wp Γ Q X (k ()) m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Jb =>
       Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                     args := (Arg.var (BitVec.ofNat 64 nd.leftIdx), Arg.var kBv, ()) } fun c =>
         Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                      args := (Arg.var (BitVec.ofNat 64 nd.rightIdx), Arg.var kBv, ()) } fun c =>
          Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
          (Expr.jump Jb.fst PUnit.unit))) Blocks.nil) fun J123 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 nd.op), Arg.imm 1, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.jump J123.fst PUnit.unit)
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofNat 64 nd.op), Arg.imm 2, ()) } fun c =>
        Expr.jnz (Arg.var c.fst) (Expr.jump J123.fst PUnit.unit)
        (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var (BitVec.ofNat 64 nd.op), Arg.imm 3, ()) } fun c =>
         Expr.jnz (Arg.var c.fst) (Expr.jump J123.fst PUnit.unit)
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var (BitVec.ofNat 64 nd.op), Arg.imm 4, ()) } fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                         args := (Arg.var (BitVec.ofNat 64 nd.leftIdx), Arg.var kBv, ()) } fun c =>
             Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ())) (Expr.jump Jb.fst PUnit.unit))
            (Expr.ret (Arg.imm 3, ())))))) m := by
  apply wp_join_group (ts := [])
    (P := fun () mJ => m = mJ ∧ VkaxXformCsgNodeOk mat inSurfs kBv.toNat nd)
  · rintro _Jb ⟨⟩ _ ⟨rfl, hNdOk⟩; exact hk hNdOk
  · intro _Jb _hJb
    apply wp_join_group (ts := [])
      (P := fun () mJ => m = mJ ∧
        (nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨ nd.op = vkabCsgDiff))
    · rintro _J123 ⟨⟩ _ ⟨rfl, hBin⟩
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hl64, wp_jnz]
      refine ⟨fun hLge => ?_, fun hLlt => ?_⟩
      · dsimp only [Arg.val] at hLge; rw [decide_eq_true_iff] at hLge
        exact hF3k fun h => by
          have hV : VkabCsgNodeValid inSurfs.length kBv.toNat nd := h.1
          unfold VkabCsgNodeValid at hV
          simp only [hNeL, ite_false, hBin, ite_true] at hV; omega
      · dsimp only [Arg.val] at hLlt; rw [decide_eq_false_iff_not] at hLlt
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hr64, wp_jnz]
        refine ⟨fun hRge => ?_, fun hRlt => ?_⟩
        · dsimp only [Arg.val] at hRge; rw [decide_eq_true_iff] at hRge
          exact hF3k fun h => by
            have hV : VkabCsgNodeValid inSurfs.length kBv.toNat nd := h.1
            unfold VkabCsgNodeValid at hV
            simp only [hNeL, ite_false, hBin, ite_true] at hV; omega
        · dsimp only [Arg.val] at hRlt; rw [decide_eq_false_iff_not] at hRlt
          have hNdValid : VkabCsgNodeValid inSurfs.length kBv.toNat nd := by
            unfold VkabCsgNodeValid; simp only [hNeL, ite_false, hBin, ite_true]
            exact ⟨by omega, by omega⟩
          rw [wp_jump]; exact _hJb () m ⟨rfl, hNdValid, fun hL' => absurd hL' hNeL⟩
    · intro _J123 _hJ123
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [wp_jnz]; refine ⟨fun h1 => ?_, fun hN1 => ?_⟩
      · dsimp only [Arg.val] at h1; rw [decide_eq_true_iff] at h1
        have hop1 : nd.op = vkabCsgUnion := by
          have := congrArg BitVec.toNat h1; rw [vkax_bv64_ofNat_toNat hop64] at this; exact this
        rw [wp_jump]; exact _hJ123 () m ⟨rfl, Or.inl hop1⟩
      · dsimp only [Arg.val] at hN1; rw [decide_eq_false_iff_not] at hN1
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [wp_jnz]; refine ⟨fun h2 => ?_, fun hN2 => ?_⟩
        · dsimp only [Arg.val] at h2; rw [decide_eq_true_iff] at h2
          have hop2 : nd.op = vkabCsgInter := by
            have := congrArg BitVec.toNat h2; rw [vkax_bv64_ofNat_toNat hop64] at this; exact this
          rw [wp_jump]; exact _hJ123 () m ⟨rfl, Or.inr (Or.inl hop2)⟩
        · dsimp only [Arg.val] at hN2; rw [decide_eq_false_iff_not] at hN2
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [wp_jnz]; refine ⟨fun h3 => ?_, fun hN3 => ?_⟩
          · dsimp only [Arg.val] at h3; rw [decide_eq_true_iff] at h3
            have hop3 : nd.op = vkabCsgDiff := by
              have := congrArg BitVec.toNat h3
              rw [vkax_bv64_ofNat_toNat hop64] at this; exact this
            rw [wp_jump]; exact _hJ123 () m ⟨rfl, Or.inr (Or.inr hop3)⟩
          · dsimp only [Arg.val] at hN3; rw [decide_eq_false_iff_not] at hN3
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            rw [wp_jnz]; refine ⟨fun h4 => ?_, fun hN4 => ?_⟩
            · dsimp only [Arg.val] at h4; rw [decide_eq_true_iff] at h4
              have hop4 : nd.op = vkabCsgComp := by
                have := congrArg BitVec.toNat h4
                rw [vkax_bv64_ofNat_toNat hop64] at this; exact this
              apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
              rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hl64, wp_jnz]
              refine ⟨fun hLge => ?_, fun hLlt => ?_⟩
              · dsimp only [Arg.val] at hLge; rw [decide_eq_true_iff] at hLge
                exact hF3k fun h => by
                  have hV : VkabCsgNodeValid inSurfs.length kBv.toNat nd := h.1
                  unfold VkabCsgNodeValid at hV; rw [hop4] at hV
                  simp [vkabCsgComp, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter, vkabCsgDiff] at hV
                  omega
              · dsimp only [Arg.val] at hLlt; rw [decide_eq_false_iff_not] at hLlt
                have hNdValid : VkabCsgNodeValid inSurfs.length kBv.toNat nd := by
                  unfold VkabCsgNodeValid; rw [hop4]
                  simp [vkabCsgComp, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter, vkabCsgDiff]
                  omega
                rw [wp_jump]
                exact _hJb () m ⟨rfl, hNdValid, fun hL' => by
                  rw [hop4] at hL'; exact absurd hL' (by decide)⟩
            · dsimp only [Arg.val] at hN4; rw [decide_eq_false_iff_not] at hN4
              exact hF3k fun h => by
                have hV : VkabCsgNodeValid inSurfs.length kBv.toNat nd := h.1
                unfold VkabCsgNodeValid at hV
                have c1 : nd.op ≠ 1 := fun e => hN1 (by rw [e]; rfl)
                have c2 : nd.op ≠ 2 := fun e => hN2 (by rw [e]; rfl)
                have c3 : nd.op ≠ 3 := fun e => hN3 (by rw [e]; rfl)
                have c4 : nd.op ≠ 4 := fun e => hN4 (by rw [e]; rfl)
                unfold vkabCsgLeaf vkabCsgUnion vkabCsgInter vkabCsgDiff vkabCsgComp at hV
                simp only [hNeL, c1, c2, c3, c4, or_self, ite_false] at hV

private theorem vkax_wp_store_csg_out_sol {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR0 : Mem 64} {outPtr sPtr nPtr outSolPtr : BitVec 64} {ns nn : Nat}
    {P : Mem 64 → Prop}
    (hMem : (VkaxWord64Slots outSolPtr 4 ⋆ P ⋆ Eq mR0) m)
    (loOS0 : loadVal mR0 i64 (outPtr + 32#64) = some outSolPtr)
    (loSP0 : loadVal mR0 i64 outPtr = some sPtr)
    (loNP0 : loadVal mR0 i64 (outPtr + 16#64) = some nPtr)
    (hRet : ∀ m', (cell64 outSolPtr sPtr ⋆ cell64 (outSolPtr + 8#64) (BitVec.ofNat 64 ns) ⋆
      cell64 (outSolPtr + 16#64) nPtr ⋆ cell64 (outSolPtr + 24#64) (BitVec.ofNat 64 nn) ⋆
      P ⋆ Eq mR0) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var (outPtr + 32#64)) fun os0 =>
       Expr.load i64 (Arg.var outPtr) fun sp0 =>
       Expr.store (t := i64) (Arg.var sp0) (Arg.var os0)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 32, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun os1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var os1, Arg.imm 8, ()) } fun p =>
        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ns)) (Arg.var p.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 32, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun os2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun np2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var os2, Arg.imm 16, ()) } fun p =>
         Expr.store (t := i64) (Arg.var np2) (Arg.var p.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var outPtr, Arg.imm 32, ()) } fun p =>
          Expr.load i64 (Arg.var p.fst) fun os3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var os3, Arg.imm 24, ()) } fun p =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nn)) (Arg.var p.fst)
          (Expr.ret (Arg.imm 1, ())))))) m := by
  obtain ⟨w0, w1, w2, w3, hmO⟩ := vkax_word64Slots_4_unpack
    (fperm% hMem : (VkaxWord64Slots outSolPtr 4 ⋆ (P ⋆ Eq mR0)) m)
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmO) loOS0)
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmO) loSP0)
  refine vkax_wp_store64_cell (fperm% hmO : (cell64 outSolPtr w0 ⋆ _) m) fun m1 hm1 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm1) loOS0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outSolPtr + 8 : BitVec 64) = outSolPtr + 8#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm1 : (cell64 (outSolPtr + 8#64) w1 ⋆ _) m1) fun m2 hm2 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm2) loOS0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 16 : BitVec 64) = outPtr + 16#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm2) loNP0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outSolPtr + 16 : BitVec 64) = outSolPtr + 16#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm2 : (cell64 (outSolPtr + 16#64) w2 ⋆ _) m2) fun m3 hm3 => ?_
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hm3) loOS0)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (outSolPtr + 24 : BitVec 64) = outSolPtr + 24#64 from rfl]
  refine vkax_wp_store64_cell (fperm% hm3 : (cell64 (outSolPtr + 24#64) w3 ⋆ _) m3) fun m4 hm4 => ?_
  exact hRet m4 (by fperm hm4)

/-- 10. **[EXPORT 3]** `brep_vkax_xform_csg`: total-correctness CSG DAG rigid/mirror transform. -/
public theorem vkax_xform_csg_wp (Γ : Env)
    (hDet : Γ.Has "brep_vkax_mat_det_sign" vkaxMatDetSignSpec)
    (hSurf : Γ.Has "brep_vkax_xform_surf" vkaxXformSurfSpec)
    (hSDiv : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec) :
    ∀ xs m Q X, vkaxXformCsgSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_csg.body xs m Q X := by
  dsimp only [brep_vkax_xform_csg, vkaxXformCsgSpec]
  rintro ⟨matPtr, inSolPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨mat, sol, sPtr, nPtr, outSolPtr, sCap, nCap, R, hMNe, hINe, hONe, hMem, hR,
      hQ⟩)
  · unfold Func.wp brep_vkax_xform_csg_body
    rcases hNull with rfl | rfl | rfl
    · sym => fsteps_nogrp
    · sym => fsteps_nogrp
    · sym => fsteps_nogrp
  · dsimp only at hMNe hINe hONe hMem hR hQ
    have hHold : VkaxHoldPost (∀ rc m',
        (rc = 1#64 ↔ VkaxXformCsgOk mat sol sCap nCap) →
        (rc = 1#64 →
          (VkaxCsgOutWritten sPtr nPtr outSolPtr (vkaxXformCsg mat sol) sCap nCap ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ R) m') →
          Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
    have hMem0 : (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
    have hF3 : VkaxHoldPost (∀ m', ¬ VkaxXformCsgOk mat sol sCap nCap →
        (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ Eq mR0) m' → Q (3#64, ()) m') :=
      ⟨fun m' hN hm' => hHold.val 3#64 m' (vkax_fail3_iff hN) (fun h => absurd h (by decide))
        (fun _ => vkax_eq_to_frame hR0 hm')⟩
    have hF5 : VkaxHoldPost (∀ m', ¬ VkaxXformCsgOk mat sol sCap nCap →
        (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ Eq mR0) m' → Q (5#64, ()) m') :=
      ⟨fun m' hN hm' => hHold.val 5#64 m' (vkax_fail5_iff hN) (fun h => absurd h (by decide))
        (fun _ => vkax_eq_to_frame hR0 hm')⟩
    have hMatRo0 : VkaxMat3RoAt matPtr mat mR0 := (hR mR0 hR0).1
    have hSolRo0 : VkaxSolidDescRoAt inSolPtr sol mR0 := (hR mR0 hR0).2.1
    have hOutRo0 : VkaxCsgOutHdrRoAt outPtr sPtr nPtr outSolPtr sCap nCap mR0 := (hR mR0 hR0).2.2
    rcases hSolRo0 with ⟨inSPtr, inNPtr, hinSNe, hinNNe, hnsLt, hnnLt,
      linSP0, linNS0, linNP0, linNN0, hinSurfs0, hinNodes0⟩
    rcases hOutRo0 with ⟨hsNe, hnNe, hosNe, hsCapLt, hnCapLt, houtSNe,
      loSP0, loSC0, loNP0, loNC0, loOS0⟩
    have hMatRo : VkaxMat3RoAt matPtr mat m := vkax_frame_mat3 hMem (fun mR hr => (hR mR hr).1)
    unfold Func.wp brep_vkax_xform_csg_body
    sym =>
      fsteps_nogrp; ftactic => apply vkax_wp_load64 (vkax_load_from_eq hMem0 linSP0)
      fsteps_nogrp; ftactic => apply vkax_wp_load64 (vkax_load_from_eq hMem0 linNP0)
      fsteps_nogrp; ftactic => apply vkax_wp_load64 (vkax_load_from_eq hMem0 loSP0)
      fsteps_nogrp; ftactic => apply vkax_wp_load64 (vkax_load_from_eq hMem0 loNP0)
      fsteps_nogrp; ftactic => apply vkax_wp_load64 (vkax_load_from_eq hMem0 loOS0)
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDet; dsimp only [vals, Arg.val, vkaxMatDetSignSpec]
        right; refine ⟨mat, hMNe, hMatRo, fun ds hOkD hBadD => ?_⟩
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [wp_jnz]; refine ⟨fun hDs0 => ?_, fun hDsNe => ?_⟩
        · dsimp only [Arg.val] at hDs0; rw [decide_eq_true_iff] at hDs0
          have hNotOk : ¬ VkaxRigidMatOk mat := fun hOk => by
            have h1 := hOkD hOk; rw [hDs0] at h1
            rcases (vkax_rigid_mat_det_sign hOk).1 with h | h <;>
              rw [h] at h1 <;> exact absurd h1 (by decide)
          exact hF3.val m (fun h => hNotOk h.1) hMem0
        · dsimp only [Arg.val] at hDsNe; rw [decide_eq_false_iff_not] at hDsNe
          have hMatOk : VkaxRigidMatOk mat :=
            Classical.byContradiction fun hBad => hDsNe (hBadD hBad)
          clear ds hOkD hBadD hDsNe
          refine vkax_wp_csg_check_hdr hMem0 hnsLt hnnLt hsCapLt hnCapLt
            linNS0 linNN0 loSC0 loNC0
            (fun h0 => hF3.val m (fun h => by have := h.2.1; omega) hMem0)
            (fun hM => hF3.val m (fun h => by have := h.2.2.1; omega) hMem0)
            (fun h0 => hF3.val m (fun h => by have := h.2.2.2.1; omega) hMem0)
            (fun hM => hF3.val m (fun h => by have := h.2.2.2.2.1; omega) hMem0)
            (fun hC => hF5.val m (fun h => by have := h.2.2.2.2.2.1; omega) hMem0)
            (fun hC => hF5.val m (fun h => by have := h.2.2.2.2.2.2.1; omega) hMem0)
            fun hnsPos hnsMax hnnPos hnnMax hnsCap hnnCap => ?_
          floop_inv
            (inv := fun (i, ()) ml =>
              i.toNat ≤ sol.surfs.length ∧
              (∀ (j : Nat) (hj : j < sol.surfs.length), j < i.toNat →
                VkaxXformSurfOk mat (sol.surfs[j]'hj)) ∧
              (VkaxArrayAt 128 VkaxSurfAt sPtr ((sol.surfs.take i.toNat).map (vkaxXformSurf mat)) ⋆
               VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * i.toNat)) (sCap - i.toNat) ⋆
               VkaxArraySlots 8 nPtr nCap ⋆ VkaxWord64Slots outSolPtr 4 ⋆ Eq mR0) ml)
            (μ := fun (i, ()) => sol.surfs.length - i.toNat)
          · fjump
            have h0n : (0 : BitVec 64).toNat = 0 := rfl
            refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
            rw [h0n]; simp only [List.take_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero,
              Nat.sub_zero]
            have h0 : sPtr + BitVec.ofNat 64 0 = sPtr := by simp
            rw [h0]; unfold VkaxCsgOutSlots at hMem0; fperm hMem0
          rename_i ml hIH1 hiLe hSurfsPrev hml
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat < sol.surfs.length := by
                  rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
                have hiCap : i.toNat < sCap := Nat.lt_of_lt_of_le hiLt hnsCap
                have hiMul : i * 128#64 = BitVec.ofNat 64 (128 * i.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, vkax_bv64_ofNat_toNat (by decide),
                      BitVec.toNat_ofNat, Nat.mul_comm]
                sym =>
                  fsteps_nogrp; ftactic =>
                    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml) linSP0)
                  fsteps_nogrp; ftactic =>
                    apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml) loSP0)
                  fsteps_nogrp
                  ftactic =>
                    have hiMul' : i * 128 = BitVec.ofNat 64 (128 * i.toNat) := hiMul
                    rw [hiMul']
                    rw [vkax_surfSlots_cons_at sPtr hiCap] at hml
                    apply wp_call_of_spec; apply hSurf
                    dsimp only [vals, Arg.val, vkaxXformSurfSpec]
                    right
                    refine ⟨mat, sol.surfs[i.toNat]'hiLt,
                      VkaxArrayAt 128 VkaxSurfAt sPtr
                        ((sol.surfs.take i.toNat).map (vkaxXformSurf mat)) ⋆
                      VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (i.toNat + 1))) (sCap -
                        (i.toNat + 1)) ⋆
                      VkaxArraySlots 8 nPtr nCap ⋆ VkaxWord64Slots outSolPtr 4 ⋆ Eq mR0,
                      hMNe, (hinSurfs0 i.toNat hiLt).1, houtSNe i.toNat hiCap, by fperm hml,
                      fun mF hmF => by
                        have hmF' : ((VkaxArrayAt 128 VkaxSurfAt sPtr
                          ((sol.surfs.take i.toNat).map (vkaxXformSurf mat)) ⋆
                          VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (i.toNat + 1))) (sCap -
                            (i.toNat + 1)) ⋆
                          VkaxArraySlots 8 nPtr nCap ⋆ VkaxWord64Slots outSolPtr 4) ⋆
                            Eq mR0) mF := by fperm hmF
                        exact ⟨vkax_frame_mat3 hmF' (fun _ heq => heq ▸ hMatRo0),
                          vkax_frame_surf hmF' (fun _ heq => heq ▸ (hinSurfs0 i.toNat hiLt).2)⟩,
                      fun rc m1 hRcIff hRcOk hRcBad => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hNe1 : rc ≠ 1#64 := hc
                          have hBad : ¬ VkaxXformSurfOk mat (sol.surfs[i.toNat]'hiLt) :=
                            fun hS => hNe1 (hRcIff.mpr hS)
                          have hm1 := hRcBad hNe1
                          have hm1' : ((VkaxSurfSlot (sPtr + BitVec.ofNat 64 (128 * i.toNat)) ⋆
                            VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * (i.toNat + 1))) (sCap -
                              (i.toNat + 1))) ⋆
                            VkaxArrayAt 128 VkaxSurfAt sPtr
                              ((sol.surfs.take i.toNat).map (vkaxXformSurf mat)) ⋆
                            VkaxArraySlots 8 nPtr nCap ⋆ VkaxWord64Slots outSolPtr 4 ⋆
                              Eq mR0) m1 := by fperm hm1
                          rw [← vkax_surfSlots_cons_at sPtr hiCap] at hm1'
                          have hRest := vkax_csg_restore_surfs
                            (surfs := (sol.surfs.take i.toNat).map (vkaxXformSurf mat))
                            (by rw [List.length_map, List.length_take, Nat.min_eq_left hiLe])
                            (Nat.le_trans hiLe hnsCap) (by fperm hm1')
                          exact hHold.val rc m1
                            ⟨fun h1 => absurd h1 hNe1, fun h =>
                              absurd (h.2.2.2.2.2.2.2.1 i.toNat hiLt) hBad⟩
                            (fun h1 => absurd h1 hNe1)
                            (fun _ => vkax_eq_to_frame hR0 hRest)
                      · ftactic =>
                          have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                          rw [hi1]; omega
                      · ftactic =>
                          have hEq1 : rc = 1#64 := hc
                          have hSiOk : VkaxXformSurfOk mat (sol.surfs[i.toNat]'hiLt) :=
                            hRcIff.mp hEq1
                          have hm1 := hRcOk hEq1
                          have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                          refine ⟨by rw [hi1]; omega, fun j hj hjl => ?_, ?_⟩
                          · rw [hi1] at hjl
                            by_cases hje : j < i.toNat
                            · exact hSurfsPrev j hj hje
                            · have hjEq : j = i.toNat := by omega
                              subst hjEq; exact hSiOk
                          · rw [hi1, vkax_list_take_succ_map _ _ hiLt,
                                vkax_arrayAt_append 128 VkaxSurfAt sPtr]
                            simp only [List.length_map, List.length_take, Nat.min_eq_left hiLe]
                            fperm hm1
            · ftactic =>
                have hiEq : i.toNat = sol.surfs.length := by
                  rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                rw [hiEq, List.take_length] at hml
                have hAllSurfs : ∀ (j : Nat) (hj : j < sol.surfs.length),
                    VkaxXformSurfOk mat (sol.surfs[j]'hj) := fun j hj =>
                  hSurfsPrev j hj (hiEq ▸ hj)
                clear hIH1 hiLe hSurfsPrev hiEq hc
                floop_inv
                  (inv := fun (k, ()) ml =>
                    k.toNat ≤ sol.nodes.length ∧
                    (∀ (j : Nat) (hj : j < sol.nodes.length), j < k.toNat →
                      VkaxXformCsgNodeOk mat sol.surfs j (sol.nodes[j]'hj)) ∧
                    (VkaxArrayAt 128 VkaxSurfAt sPtr (sol.surfs.map (vkaxXformSurf mat)) ⋆
                     VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * sol.surfs.length)) (sCap -
                       sol.surfs.length) ⋆
                     VkaxArrayAt 64 VkaxCsgNodeAt nPtr
                       ((sol.nodes.take k.toNat).map (vkaxXformCsgNode mat sol.surfs)) ⋆
                     VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * k.toNat)) (nCap - k.toNat) ⋆
                     VkaxWord64Slots outSolPtr 4 ⋆ Eq mR0) ml)
                  (μ := fun (k, ()) => sol.nodes.length - k.toNat)
                · fjump
                  have h0n : (0 : BitVec 64).toNat = 0 := rfl
                  refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ hj =>
                    by rw [h0n] at hj; omega, ?_⟩
                  rw [h0n]; simp only [List.take_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero,
                    Nat.sub_zero]
                  have h0 : nPtr + BitVec.ofNat 64 0 = nPtr := by simp
                  rw [h0]; fperm hml
                rename_i ml2 hIH2 hkLe hNodesPrev hml2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkLt : k.toNat < sol.nodes.length := by
                        rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
                      have hkCap : k.toNat < nCap := Nat.lt_of_lt_of_le hkLt hnnCap
                      have hkMul : k * 64#64 = BitVec.ofNat 64 (64 * k.toNat) := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_mul, vkax_bv64_ofNat_toNat (by decide),
                            BitVec.toNat_ofNat, Nat.mul_comm]
                      have hF3k : VkaxHoldPost (¬ VkaxXformCsgNodeOk mat sol.surfs k.toNat
                          (sol.nodes[k.toNat]'hkLt) → Q (3#64, ()) ml2) :=
                        ⟨fun hN => hF3.val ml2 (fun h => hN (h.2.2.2.2.2.2.2.2 k.toNat hkLt))
                          (vkax_csg_restore_all (by simp) hnsCap
                            (by simp [List.length_take, Nat.min_eq_left hkLe])
                            (Nat.le_trans hkLe hnnCap) hml2)⟩
                      rcases hinNodes0 k.toNat hkLt with ⟨hop64, hl64, hr64, hh64, hloR, hhiR,
                        lop0, ll0, lr0, lh0, lzlo0, lzhi0⟩
                      let nd := sol.nodes[k.toNat]'hkLt
                      have lNP : loadVal ml2 i64 (inSolPtr + 16#64) = some inNPtr :=
                        vkax_load_from_eq (fperm% hml2) linNP0
                      have hkMul' : k * 64 = BitVec.ofNat 64 (64 * k.toNat) := hkMul
                      sym =>
                        fsteps_nogrp; ftactic => apply vkax_wp_load64 lNP
                        fsteps_nogrp; ftactic =>
                          rw [hkMul']; apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lop0)
                        fsteps_nogrp; ftactic => apply vkax_wp_load64 lNP
                        fsteps_nogrp; ftactic =>
                          rw [hkMul']; apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) ll0)
                        fsteps_nogrp; ftactic => apply vkax_wp_load64 lNP
                        fsteps_nogrp; ftactic =>
                          rw [hkMul']; apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lr0)
                        fsteps_nogrp; ftactic => apply vkax_wp_load64 lNP
                        fsteps_nogrp; ftactic =>
                          rw [hkMul']; apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lh0)
                        fsteps_nogrp; ftactic => apply vkax_wp_load64 lNP
                        fsteps_nogrp; ftactic =>
                          rw [hkMul']; apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lzlo0)
                        fsteps_nogrp; ftactic => apply vkax_wp_load64 lNP
                        fsteps_nogrp; ftactic =>
                          rw [hkMul']; apply vkax_wp_load64 (vkax_load_from_eq (fperm% hml2) lzhi0)
                        fsteps_nogrp
                        ftactic =>
                          let outNd := vkaxXformCsgNode mat sol.surfs nd
                          apply wp_join_group (ts := [i64, i64])
                            (P := fun (zlo', zhi', ()) mJ => ml2 = mJ ∧
                              VkaxXformCsgNodeOk mat sol.surfs k.toNat nd ∧
                              zlo' = BitVec.ofInt 64 outNd.zLo ∧
                              zhi' = BitVec.ofInt 64 outNd.zHi)
                          · rintro _Jn ⟨zlo', zhi', ⟨⟩⟩ _ ⟨rfl, hNdOk, rfl, rfl⟩
                            have hOutRng := vkax_csg_node_out_in64 hAllSurfs hNdOk
                              ⟨hop64, hl64, hr64, hh64, hloR, hhiR⟩
                            have hOutFlds : outNd.op = nd.op ∧ outNd.leftIdx = nd.leftIdx ∧
                                outNd.rightIdx = nd.rightIdx ∧ outNd.hasSlab = nd.hasSlab := by
                              dsimp only [outNd, vkaxXformCsgNode]
                              split
                              · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
                              · exact ⟨rfl, rfl, rfl, rfl⟩
                            rw [vkax_arraySlots_cons_at 8 nPtr hkCap] at hml2
                            refine vkax_wp_store_csg_node hkMul hOutRng hOutFlds
                              (fperm% hml2) loNP0 fun m8 hm8 => ?_
                            apply vkax_wp_add64; dsimp only [Arg.val]
                            have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                              rw [BitVec.toNat_add, vkax_bv64_ofNat_toNat (by decide),
                                  Nat.mod_eq_of_lt (by omega)]
                            apply hIH2 (k + 1#64, ()) m8 (by rw [hk1]; omega)
                            refine ⟨by rw [hk1]; omega, fun j hj hjl => ?_, ?_⟩
                            · rw [hk1] at hjl
                              by_cases hje : j < k.toNat
                              · exact hNodesPrev j hj hje
                              · have hjEq : j = k.toNat := by omega
                                subst hjEq; exact hNdOk
                            · rw [hk1, vkax_list_take_succ_map _ _ hkLt,
                                  vkax_arrayAt_append 64 VkaxCsgNodeAt nPtr]
                              simp only [List.length_map, List.length_take, Nat.min_eq_left hkLe]
                              fperm hm8
                          · intro _Jn _hJn
                            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                            rw [wp_jnz]; refine ⟨fun hOp0 => ?_, fun hOpNe => ?_⟩
                            · dsimp only [Arg.val] at hOp0; rw [decide_eq_true_iff] at hOp0
                              have hop0 : nd.op = vkabCsgLeaf := by
                                have := congrArg BitVec.toNat hOp0
                                rw [vkax_bv64_ofNat_toNat hop64] at this; exact this
                              exact vkax_wp_csg_check_leaf hSDiv hop0 hnsLt hnsMax
                                hl64 hr64 hh64 hloR hhiR hAllSurfs (fperm% hml2)
                                linSP0 loSP0 (fun j hj => (hinSurfs0 j hj).2.2.2.2.1)
                                hF3k.val fun hNdOk => by
                                  rw [wp_jump]; exact _hJn _ ml2 ⟨rfl, hNdOk, rfl, rfl⟩
                            · dsimp only [Arg.val] at hOpNe; rw [decide_eq_false_iff_not] at hOpNe
                              have hNeL : nd.op ≠ vkabCsgLeaf := fun e => hOpNe (by rw [e]; rfl)
                              exact vkax_wp_csg_check_nonleaf hNeL hop64 hl64 hr64 hF3k.val
                                fun hNdOk => by
                                  rw [wp_jump]; apply _hJn; dsimp only [vals, Arg.val]
                                  refine ⟨rfl, hNdOk, ?_, ?_⟩ <;>
                                    (dsimp only [outNd, vkaxXformCsgNode]
                                     simp only [hNeL, false_and, ite_false]; rfl)
                  · ftactic =>
                      have hkEq : k.toNat = sol.nodes.length := by
                        rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                      rw [hkEq, List.take_length] at hml2
                      have hAllNodes : ∀ (j : Nat) (hj : j < sol.nodes.length),
                          VkaxXformCsgNodeOk mat sol.surfs j (sol.nodes[j]'hj) := fun j hj =>
                        hNodesPrev j hj (hkEq ▸ hj)
                      have hCsgOk : VkaxXformCsgOk mat sol sCap nCap :=
                        ⟨hMatOk, hnsPos, hnsMax, hnnPos, hnnMax, hnsCap, hnnCap, hAllSurfs,
                          hAllNodes⟩
                      rw [show (outPtr + 32 : BitVec 64) = outPtr + 32#64 from rfl]
                      exact vkax_wp_store_csg_out_sol (fperm% hml2) loOS0 loSP0 loNP0
                        fun m4 hm4 => by
                        have hmW : (VkaxCsgOutWritten sPtr nPtr outSolPtr
                            (vkaxXformCsg mat sol) sCap nCap ⋆ Eq mR0) m4 := by
                          unfold VkaxCsgOutWritten; dsimp only [vkaxXformCsg]
                          simp only [List.length_map]; fperm hm4
                        exact hHold.val 1#64 m4 ⟨fun _ => hCsgOk, fun _ => rfl⟩
                          (fun _ => vkax_eq_to_frame hR0 hmW) (fun h => absurd rfl h)

/-! ## 4. Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_stride_add
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_stride_succ
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_mul_stride_eq
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_sep_weaken_l'
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_sep_weaken_r'
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_sep_ex_l'
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_arrayAt_append
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_arrayAt_to_slotArray
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_arrayAt_to_arraySlots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_arrayAt_to_surfSlots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surfSlots_cons_at
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_arraySlots_cons_at
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_slotArray_cons_at
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surfSlots_join
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_arraySlots_join
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_slotArray_join
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_arrayAt_get_surf_fs
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_word64Slots_4_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_word64Slots_8_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_csgNodeAt_to_slots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_csgNodeAt_of_stores
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_solidDesc
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_csgOutHdr
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_udiv64
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_sub64
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_eq_to_frame
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_load_from_eq
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_list_take_succ_map
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_mat_mul_axis_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_surf_frame_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_surf_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_csg_wp

end LeanQbe.T.Examples.BRep.Proofs
