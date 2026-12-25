/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformSurfCsgWp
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
# FrameCalc V2.10 Shell Transform Separation & Copy Helpers for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformShellHelpers.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) Tier-1 total-
correctness WP proofs for Functions `11`–`12` plus reusable shell-struct separation helpers:
11. `vkax_xform_shell_geom_wp`
12. `vkax_xform_shell_wp` (**[EXPORT 4]**)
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

/-! ## 1. Reusable Shell Struct Slot/Unpack/Restore Helpers (`vkax*`) -/

private theorem vkax_w64_s {a w : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a w ⋆ P) m) : ((fun mx => ∃ v, cell64 a v mx) ⋆ P) m :=
  vkax_sep_weaken_l' h fun _ c => ⟨w, c⟩

private theorem vkax_w32_s {a : BitVec 64} {w : BitVec 32} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) a w ⋆ P) m) : ((fun mx => ∃ v, cell (t := i32) a v mx) ⋆ P) m :=
  vkax_sep_weaken_l' h fun _ c => ⟨w, c⟩

public theorem vkax_word64Slots_2_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxWord64Slots p 2 ⋆ R) m) :
    ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m := by
  simp only [VkaxWord64Slots] at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, by fperm h⟩

public theorem vkax_word64Slots_4_split_1_3 (p : BitVec 64) :
    VkaxWord64Slots p 4 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆ VkaxWord64Slots (p + 8#64) 3) := by
  simp only [VkaxWord64Slots]

public theorem vkax_word64Slots_4_split_3_1 (p : BitVec 64) :
    VkaxWord64Slots p 4 =
      (VkaxWord64Slots p 3 ⋆ (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m)) := by
  simp only [VkaxWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkax_stepVertAt_to_slots {p : BitVec 64} {v : VkabStepVertModel} {m : Mem 64}
    (h : VkaxStepVertAt p v m) : VkaxWord64Slots p 4 m := by
  rw [vkax_word64Slots_4_split_1_3]
  rcases h with ⟨_, hC⟩
  exact vkax_sep_weaken_r' (vkax_w64_s hC) fun _ hs => vkax_stepVec3At_to_slots hs

public theorem vkax_stepCtrlPtAt_to_slots {p : BitVec 64} {c : VkabStepCtrlPtModel} {m : Mem 64}
    (h : VkaxStepCtrlPtAt p c m) : VkaxWord64Slots p 4 m := by
  rw [vkax_word64Slots_4_split_3_1]
  rcases h with ⟨_, hC⟩
  exact vkax_sep_weaken_r' (vkax_sep_weaken_l' hC fun _ hs => vkax_stepVec3At_to_slots hs)
    fun _ c0 => ⟨_, c0⟩

public theorem vkax_stepKnotAt_to_slots {p : BitVec 64} {k : VkabStepKnotModel} {m : Mem 64}
    (h : VkaxStepKnotAt p k m) : VkaxWord64Slots p 2 m := by
  rcases h with ⟨_, _, hC⟩
  have h1 := vkax_w64_s (fperm% hC : (cell64 p _ ⋆ _) m)
  have h2 := vkax_w64_s (fperm% h1 : (cell64 (p + 8#64) _ ⋆ _) m)
  simp only [VkaxWord64Slots]; fperm h2

public theorem vkax_stepPt2At_to_slots {p : BitVec 64} {pt : VkabStepPt2Model} {m : Mem 64}
    (h : VkaxStepPt2At p pt m) : VkaxWord64Slots p 2 m := by
  rcases h with ⟨_, _, hC⟩
  have h1 := vkax_w64_s (fperm% hC : (cell64 p _ ⋆ _) m)
  have h2 := vkax_w64_s (fperm% h1 : (cell64 (p + 8#64) _ ⋆ _) m)
  simp only [VkaxWord64Slots]; fperm h2

public theorem vkax_stepPcurveAt_to_slot {p : BitVec 64} {pc : VkabStepPcurveModel} {m : Mem 64}
    (h : VkaxStepPcurveAt p pc m) : VkaxStepPcurveSlot p m := by
  rcases h with ⟨_, _, _, _, _, _, hC⟩
  have h := vkax_w32_s (fperm% hC : (cell (t := i32) p _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 4#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 8#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 12#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 16#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 20#64) _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 24#64) _ ⋆ _) m)
  unfold VkaxStepPcurveSlot; fperm h

public theorem vkax_stepPcurveSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxStepPcurveSlot p ⋆ R) m) :
    ∃ (w0 w1 w2 w3 w4 w5 : BitVec 32) (w6 : BitVec 64),
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆
       cell (t := i32) (p + 16#64) w4 ⋆ cell (t := i32) (p + 20#64) w5 ⋆
       cell64 (p + 24#64) w6 ⋆ R) m := by
  unfold VkaxStepPcurveSlot at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell (t := i32) p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 12#64) w mx) ⋆ _) m)
  obtain ⟨w4, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w5, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 20#64) w mx) ⋆ _) m)
  obtain ⟨w6, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, w4, w5, w6, by fperm h⟩

public theorem vkax_word64Slots_11_split (p : BitVec 64) :
    VkaxWord64Slots (p + 56#64) 11 =
      (VkaxWord64Slots (p + 56#64) 3 ⋆ VkaxWord64Slots (p + 80#64) 3 ⋆
       VkaxWord64Slots (p + 104#64) 3 ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 128#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 136#64) w m)) := by
  have hS : ∀ (a : BitVec 64) (n : Nat),
      VkaxWord64Slots (p + a) (n + 1) =
        ((fun m => ∃ w, cell64 (p + a) w m) ⋆ VkaxWord64Slots (p + (a + 8#64)) n) := by
    intro a n; simp only [VkaxWord64Slots, BitVec.add_assoc]
  rw [hS 56#64 10, show (56#64 : BitVec 64) + 8#64 = 64#64 from rfl]
  rw [hS 64#64 9, show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl]
  rw [hS 72#64 8, show (72#64 : BitVec 64) + 8#64 = 80#64 from rfl]
  rw [hS 80#64 7, show (80#64 : BitVec 64) + 8#64 = 88#64 from rfl]
  rw [hS 88#64 6, show (88#64 : BitVec 64) + 8#64 = 96#64 from rfl]
  rw [hS 96#64 5, show (96#64 : BitVec 64) + 8#64 = 104#64 from rfl]
  rw [hS 104#64 4, show (104#64 : BitVec 64) + 8#64 = 112#64 from rfl]
  rw [hS 112#64 3, show (112#64 : BitVec 64) + 8#64 = 120#64 from rfl]
  rw [hS 120#64 2, show (120#64 : BitVec 64) + 8#64 = 128#64 from rfl]
  rw [hS 128#64 1, show (128#64 : BitVec 64) + 8#64 = 136#64 from rfl]
  rw [hS 136#64 0]; simp only [VkaxWord64Slots, BitVec.add_assoc]
  rw [show (56#64 : BitVec 64) + 8#64 = 64#64 from rfl,
      show (56#64 : BitVec 64) + (8#64 + 8#64) = 72#64 from rfl,
      show (80#64 : BitVec 64) + 8#64 = 88#64 from rfl,
      show (80#64 : BitVec 64) + (8#64 + 8#64) = 96#64 from rfl,
      show (104#64 : BitVec 64) + 8#64 = 112#64 from rfl,
      show (104#64 : BitVec 64) + (8#64 + 8#64) = 120#64 from rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkax_stepFrameAt_to_slots {p : BitVec 64} {fr : VkabStepFrameModel} {m : Mem 64}
    (h : VkaxStepFrameAt (p + 56#64) fr m) :
    (VkaxWord64Slots (p + 56#64) 3 ⋆ VkaxWord64Slots (p + 80#64) 3 ⋆
     VkaxWord64Slots (p + 104#64) 3) m := by
  unfold VkaxStepFrameAt at h
  rw [show p + 56#64 + 24#64 = p + 80#64 by rw [BitVec.add_assoc]; rfl,
      show p + 56#64 + 48#64 = p + 104#64 by rw [BitVec.add_assoc]; rfl] at h
  have h1 := vkax_sep_weaken_l' (fperm% h : (VkaxStepVec3At (p + 56#64) fr.orig ⋆ _) m)
    fun _ hx => vkax_stepVec3At_to_slots hx
  have h2 := vkax_sep_weaken_l' (fperm% h1 : (VkaxStepVec3At (p + 80#64) fr.ax ⋆ _) m)
    fun _ hx => vkax_stepVec3At_to_slots hx
  have h3 := vkax_sep_weaken_l' (fperm% h2 : (VkaxStepVec3At (p + 104#64) fr.refDir ⋆ _) m)
    fun _ hx => vkax_stepVec3At_to_slots hx
  fperm h3

public theorem vkax_stepEdgeAt_to_slot {p : BitVec 64} {ed : VkabStepEdgeModel} {m : Mem 64}
    (h : VkaxStepEdgeAt p ed m) : VkaxStepEdgeSlot p m := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hC⟩
  have h := vkax_w32_s (fperm% hC : (cell (t := i32) p _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 4#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 8#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 12#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 16#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 20#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 24#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 28#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 32#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 36#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 40#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 44#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 48#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 52#64) _ ⋆ _) m)
  have h : ((VkaxWord64Slots (p + 56#64) 3 ⋆ VkaxWord64Slots (p + 80#64) 3 ⋆
      VkaxWord64Slots (p + 104#64) 3) ⋆ _) m :=
    vkax_sep_weaken_l' (fperm% h : (VkaxStepFrameAt (p + 56#64) ed.frame ⋆ _) m)
      fun _ hf => vkax_stepFrameAt_to_slots hf
  have h := vkax_w64_s (fperm% h : (cell64 (p + 128#64) _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 136#64) _ ⋆ _) m)
  unfold VkaxStepEdgeSlot; rw [vkax_word64Slots_11_split]; fperm h

public theorem vkax_stepEdgeSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxStepEdgeSlot p ⋆ R) m) :
    ∃ (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : BitVec 32) (q0 q1 : BitVec 64),
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆
       cell (t := i32) (p + 16#64) w4 ⋆ cell (t := i32) (p + 20#64) w5 ⋆
       cell (t := i32) (p + 24#64) w6 ⋆ cell (t := i32) (p + 28#64) w7 ⋆
       cell (t := i32) (p + 32#64) w8 ⋆ cell (t := i32) (p + 36#64) w9 ⋆
       cell (t := i32) (p + 40#64) w10 ⋆ cell (t := i32) (p + 44#64) w11 ⋆
       cell (t := i32) (p + 48#64) w12 ⋆ cell (t := i32) (p + 52#64) w13 ⋆
       VkaxWord64Slots (p + 56#64) 3 ⋆ VkaxWord64Slots (p + 80#64) 3 ⋆
       VkaxWord64Slots (p + 104#64) 3 ⋆
       cell64 (p + 128#64) q0 ⋆ cell64 (p + 136#64) q1 ⋆ R) m := by
  unfold VkaxStepEdgeSlot at h; rw [vkax_word64Slots_11_split] at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell (t := i32) p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 12#64) w mx) ⋆ _) m)
  obtain ⟨w4, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w5, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 20#64) w mx) ⋆ _) m)
  obtain ⟨w6, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 24#64) w mx) ⋆ _) m)
  obtain ⟨w7, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 28#64) w mx) ⋆ _) m)
  obtain ⟨w8, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 32#64) w mx) ⋆ _) m)
  obtain ⟨w9, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 36#64) w mx) ⋆ _) m)
  obtain ⟨w10, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 40#64) w mx) ⋆ _) m)
  obtain ⟨w11, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 44#64) w mx) ⋆ _) m)
  obtain ⟨w12, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 48#64) w mx) ⋆ _) m)
  obtain ⟨w13, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 52#64) w mx) ⋆ _) m)
  obtain ⟨q0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 128#64) w mx) ⋆ _) m)
  obtain ⟨q1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 136#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, q0, q1, by fperm h⟩

public theorem vkax_stepHeAt_to_slot {p : BitVec 64} {he : VkabStepHeModel} {m : Mem 64}
    (h : VkaxStepHeAt p he m) : VkaxStepHeSlot p m := by
  rcases h with ⟨_, _, _, _, _, _, _, hC⟩
  have h := vkax_w32_s (fperm% hC : (cell (t := i32) p _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 4#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 8#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 12#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 16#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 20#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 24#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 28#64) _ ⋆ _) m)
  unfold VkaxStepHeSlot; fperm h

public theorem vkax_stepHeSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxStepHeSlot p ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32,
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆
       cell (t := i32) (p + 16#64) w4 ⋆ cell (t := i32) (p + 20#64) w5 ⋆
       cell (t := i32) (p + 24#64) w6 ⋆ cell (t := i32) (p + 28#64) w7 ⋆ R) m := by
  unfold VkaxStepHeSlot at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell (t := i32) p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 12#64) w mx) ⋆ _) m)
  obtain ⟨w4, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w5, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 20#64) w mx) ⋆ _) m)
  obtain ⟨w6, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 24#64) w mx) ⋆ _) m)
  obtain ⟨w7, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 28#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, by fperm h⟩

public theorem vkax_stepLoopAt_to_slot {p : BitVec 64} {lp : VkabStepLoopModel} {m : Mem 64}
    (h : VkaxStepLoopAt p lp m) : VkaxStepLoopSlot p m := by
  rcases h with ⟨_, _, _, _, hC⟩
  have h := vkax_w32_s (fperm% hC : (cell (t := i32) p _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 4#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 8#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 12#64) _ ⋆ _) m)
  unfold VkaxStepLoopSlot; fperm h

public theorem vkax_stepLoopSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxStepLoopSlot p ⋆ R) m) :
    ∃ w0 w1 w2 w3 : BitVec 32,
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆ R) m := by
  unfold VkaxStepLoopSlot at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell (t := i32) p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 12#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, by fperm h⟩

public theorem vkax_faceAt_to_slots {p : BitVec 64} {fc : VkabFaceModel} {m : Mem 64}
    (h : VkaxFaceAt p fc m) : VkaxWord64Slots p 8 m := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hC⟩
  have h := vkax_w64_s (fperm% hC : (cell64 p _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 8#64) _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 16#64) _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 24#64) _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 32#64) _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 40#64) _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 48#64) _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 56#64) _ ⋆ _) m)
  simp only [VkaxWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
      show p + 40#64 + 8#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
      show p + 48#64 + 8#64 = p + 56#64 by rw [BitVec.add_assoc]; rfl]
  fperm h

public theorem vkax_stepShellAt_to_slot {p : BitVec 64} {sh : VkabStepShellModel} {m : Mem 64}
    (h : VkaxStepShellAt p sh m) : VkaxStepShellSlot p m := by
  rcases h with ⟨_, _, _, _, _, hC⟩
  have h := vkax_w32_s (fperm% hC : (cell (t := i32) p _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 4#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 8#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 12#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 16#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 20#64) _ ⋆ _) m)
  have h := vkax_w64_s (fperm% h : (cell64 (p + 24#64) _ ⋆ _) m)
  unfold VkaxStepShellSlot; fperm h

public theorem vkax_stepShellSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxStepShellSlot p ⋆ R) m) :
    ∃ (w0 w1 w2 w3 w4 w5 : BitVec 32) (w6 : BitVec 64),
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆
       cell (t := i32) (p + 16#64) w4 ⋆ cell (t := i32) (p + 20#64) w5 ⋆
       cell64 (p + 24#64) w6 ⋆ R) m := by
  unfold VkaxStepShellSlot at h
  obtain ⟨w0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell (t := i32) p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 12#64) w mx) ⋆ _) m)
  obtain ⟨w4, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w5, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx =>
    ∃ w, cell (t := i32) (p + 20#64) w mx) ⋆ _) m)
  obtain ⟨w6, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, w4, w5, w6, by fperm h⟩

public theorem vkax_stepSolidAt_to_slot {p : BitVec 64} {so : VkabStepSolidModel} {m : Mem 64}
    (h : VkaxStepSolidAt p so m) : VkaxStepLoopSlot p m := by
  rcases h with ⟨_, _, _, hC⟩
  have h := vkax_w32_s (fperm% hC : (cell (t := i32) p _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 4#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 8#64) _ ⋆ _) m)
  have h := vkax_w32_s (fperm% h : (cell (t := i32) (p + 12#64) _ ⋆ _) m)
  unfold VkaxStepLoopSlot; fperm h

public theorem vkax_word64Slots_14_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkaxWord64Slots p 14 ⋆ R) m) :
    ∃ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 : BitVec 64,
      (cell64 p q0 ⋆ cell64 (p + 8#64) q1 ⋆ cell64 (p + 16#64) q2 ⋆
       cell64 (p + 24#64) q3 ⋆ cell64 (p + 32#64) q4 ⋆ cell64 (p + 40#64) q5 ⋆
       cell64 (p + 48#64) q6 ⋆ cell64 (p + 56#64) q7 ⋆ cell64 (p + 64#64) q8 ⋆
       cell64 (p + 72#64) q9 ⋆ cell64 (p + 80#64) q10 ⋆ cell64 (p + 88#64) q11 ⋆
       cell64 (p + 96#64) q12 ⋆ cell64 (p + 104#64) q13 ⋆ R) m := by
  have hS : ∀ (a : BitVec 64) (n : Nat),
      VkaxWord64Slots (p + a) (n + 1) =
        ((fun mx => ∃ w, cell64 (p + a) w mx) ⋆ VkaxWord64Slots (p + (a + 8#64)) n) := by
    intro a n; simp only [VkaxWord64Slots, BitVec.add_assoc]
  rw [VkaxWord64Slots] at h
  rw [hS 8#64 12, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl] at h
  rw [hS 16#64 11, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl] at h
  rw [hS 24#64 10, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl] at h
  rw [hS 32#64 9, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl] at h
  rw [hS 40#64 8, show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl] at h
  rw [hS 48#64 7, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl] at h
  rw [hS 56#64 6, show (56#64 : BitVec 64) + 8#64 = 64#64 from rfl] at h
  rw [hS 64#64 5, show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl] at h
  rw [hS 72#64 4, show (72#64 : BitVec 64) + 8#64 = 80#64 from rfl] at h
  rw [hS 80#64 3, show (80#64 : BitVec 64) + 8#64 = 88#64 from rfl] at h
  rw [hS 88#64 2, show (88#64 : BitVec 64) + 8#64 = 96#64 from rfl] at h
  rw [hS 96#64 1, show (96#64 : BitVec 64) + 8#64 = 104#64 from rfl] at h
  rw [hS 104#64 0] at h; simp only [VkaxWord64Slots] at h
  obtain ⟨q0, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨q1, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨q2, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨q3, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  obtain ⟨q4, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 32#64) w mx) ⋆ _) m)
  obtain ⟨q5, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 40#64) w mx) ⋆ _) m)
  obtain ⟨q6, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 48#64) w mx) ⋆ _) m)
  obtain ⟨q7, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 56#64) w mx) ⋆ _) m)
  obtain ⟨q8, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 64#64) w mx) ⋆ _) m)
  obtain ⟨q9, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 72#64) w mx) ⋆ _) m)
  obtain ⟨q10, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 80#64) w mx) ⋆ _) m)
  obtain ⟨q11, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 88#64) w mx) ⋆ _) m)
  obtain ⟨q12, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 96#64) w mx) ⋆ _) m)
  obtain ⟨q13, h⟩ := vkax_sep_ex_l' (fperm% h : ((fun mx => ∃ w, cell64 (p + 104#64) w mx) ⋆ _) m)
  exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, by fperm h⟩

public theorem vkax_array_restore_words {α : Type} {words : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop}
    (hw : ∀ p x m, P p x m → VkaxWord64Slots p words m)
    {base : BitVec 64} {xs : List α} {k cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : xs.length = k) (hCap : k ≤ cap)
    (h : (VkaxArrayAt (8 * words) P base xs ⋆
          VkaxArraySlots words (base + BitVec.ofNat 64 (8 * words * k)) (cap - k) ⋆ R) m) :
    (VkaxArraySlots words base cap ⋆ R) m := by
  have h1 := vkax_sep_weaken_l' (fperm% h : (VkaxArrayAt (8 * words) P base xs ⋆ _) m)
    fun _ hx => hLen ▸ vkax_arrayAt_to_arraySlots hw hx
  have h2 := vkax_sep_weaken_l'
    (fperm% h1 : ((VkaxArraySlots words base k ⋆
      VkaxArraySlots words (base + BitVec.ofNat 64 (8 * words * k)) (cap - k)) ⋆ R) m)
    fun _ hx => by
      have hj := vkax_arraySlots_join words base k (cap - k) hx
      rwa [Nat.add_sub_of_le hCap] at hj
  fperm h2

public theorem vkax_array_restore_surf {base : BitVec 64} {xs : List VkabSurfModel}
    {k cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : xs.length = k) (hCap : k ≤ cap)
    (h : (VkaxArrayAt 128 VkaxSurfAt base xs ⋆
          VkaxSurfSlots (base + BitVec.ofNat 64 (128 * k)) (cap - k) ⋆ R) m) :
    (VkaxSurfSlots base cap ⋆ R) m := by
  have h1 := vkax_sep_weaken_l' (fperm% h : (VkaxArrayAt 128 VkaxSurfAt base xs ⋆ _) m)
    fun _ hx => hLen ▸ vkax_arrayAt_to_surfSlots hx
  have h2 := vkax_sep_weaken_l'
    (fperm% h1 : ((VkaxSurfSlots base k ⋆
      VkaxSurfSlots (base + BitVec.ofNat 64 (128 * k)) (cap - k)) ⋆ R) m)
    fun _ hx => by
      have hj := vkax_surfSlots_join base k (cap - k) hx
      rwa [Nat.add_sub_of_le hCap] at hj
  fperm h2

public theorem vkax_array_restore_slot {α : Type} {stride : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop} {S : BitVec 64 → Mem 64 → Prop}
    (hw : ∀ p x m, P p x m → S p m)
    {base : BitVec 64} {xs : List α} {k cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : xs.length = k) (hCap : k ≤ cap)
    (h : (VkaxArrayAt stride P base xs ⋆
          VkaxSlotArray stride S (base + BitVec.ofNat 64 (stride * k)) (cap - k) ⋆ R) m) :
    (VkaxSlotArray stride S base cap ⋆ R) m := by
  have h1 := vkax_sep_weaken_l' (fperm% h : (VkaxArrayAt stride P base xs ⋆ _) m)
    fun _ hx => hLen ▸ vkax_arrayAt_to_slotArray hw hx
  have h2 := vkax_sep_weaken_l'
    (fperm% h1 : ((VkaxSlotArray stride S base k ⋆
      VkaxSlotArray stride S (base + BitVec.ofNat 64 (stride * k)) (cap - k)) ⋆ R) m)
    fun _ hx => by
      have hj := vkax_slotArray_join stride S base k (cap - k) hx
      rwa [Nat.add_sub_of_le hCap] at hj
  fperm h2

public theorem vkax_shellGeomWritten_to_slots {outP : VkaxShellPtrs} {sh : VkabShellModel}
    {outC : VkaxShellCaps} {R : Mem 64 → Prop} {m : Mem 64}
    (hC : sh.verts.length ≤ outC.vertsCap ∧ sh.surfs.length ≤ outC.surfsCap ∧
          sh.ctrlPts.length ≤ outC.ctrlCap ∧ sh.knots.length ≤ outC.knotsCap ∧
          sh.pcurvePts.length ≤ outC.pcurvePtCap ∧ sh.pcurves.length ≤ outC.pcurvesCap ∧
          sh.edges.length ≤ outC.edgesCap)
    (h : (VkaxShellGeomWritten outP sh outC ⋆ R) m) :
    (VkaxShellGeomSlots outP outC ⋆ R) m := by
  unfold VkaxShellGeomWritten at h
  have h := vkax_array_restore_words (fun _ _ _ => vkax_stepVertAt_to_slots) rfl hC.1 (by fperm h)
  have h := vkax_array_restore_surf rfl hC.2.1 (by fperm h)
  have h := vkax_array_restore_words (fun _ _ _ =>
    vkax_stepCtrlPtAt_to_slots) rfl hC.2.2.1 (by fperm h)
  have h := vkax_array_restore_words (fun _ _ _ =>
    vkax_stepKnotAt_to_slots) rfl hC.2.2.2.1 (by fperm h)
  have h := vkax_array_restore_words (fun _ _ _ =>
    vkax_stepPt2At_to_slots) rfl hC.2.2.2.2.1 (by fperm h)
  have h := vkax_array_restore_slot (fun _ _ _ hx =>
    vkax_stepPcurveAt_to_slot hx) rfl hC.2.2.2.2.2.1 (by fperm h)
  have h := vkax_array_restore_slot (fun _ _ _ hx =>
    vkax_stepEdgeAt_to_slot hx) rfl hC.2.2.2.2.2.2 (by fperm h)
  unfold VkaxShellGeomSlots; fperm h

public theorem vkax_bv64_mul_stride_var (i : BitVec 64) (stride : Nat) (hs : stride < 2 ^ 16) :
    i * BitVec.ofNat 64 stride = BitVec.ofNat 64 (stride * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, vkax_bv64_ofNat_toNat (by omega), BitVec.toNat_ofNat, Nat.mul_comm]

public theorem vkax_frame_eq_mat3 {P : Mem 64 → Prop} {mR0 m : Mem 64} {p : BitVec 64}
    {mat : VkaxMat3Model} (h : (P ⋆ Eq mR0) m) (h0 : VkaxMat3RoAt p mat mR0) :
    VkaxMat3RoAt p mat m :=
  vkax_frame_mat3 h fun _ heq => heq ▸ h0

public theorem vkax_frame_eq_stepVec3 {P : Mem 64 → Prop} {mR0 m : Mem 64} {p : BitVec 64}
    {v : VkabStepVec3Model} (h : (P ⋆ Eq mR0) m) (h0 : VkaxStepVec3RoAt p v mR0) :
    VkaxStepVec3RoAt p v m :=
  vkax_frame_stepVec3 h fun _ heq => heq ▸ h0

public theorem vkax_frame_eq_surf {P : Mem 64 → Prop} {mR0 m : Mem 64} {p : BitVec 64}
    {s : VkabSurfModel} (h : (P ⋆ Eq mR0) m) (h0 : VkaxSurfRoAt p s mR0) :
    VkaxSurfRoAt p s m :=
  vkax_frame_surf h fun _ heq => heq ▸ h0

public theorem vkax_frame_eq_shellHdr {P : Mem 64 → Prop} {mR0 m : Mem 64} {p : BitVec 64}
    {hd : VkabShellHdrModel} (h : (P ⋆ Eq mR0) m) (h0 : VkaxShellHdrRoAt p hd mR0) :
    VkaxShellHdrRoAt p hd m := by
  have hm := fun {t : Ty} {a : BitVec 64} {v : Val t} (hl : loadVal mR0 t a = some v) =>
    vkax_load_from_eq h hl
  rcases h0 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
    hm l0, hm l1, hm l2, hm l3, hm l4, hm l5, hm l6, hm l7, hm l8, hm l9, hm l10, hm l11, hm l12,
      hm l13⟩

public theorem vkax_frame_eq_shellBufs {P : Mem 64 → Prop} {mR0 m : Mem 64} {p : BitVec 64}
    {ptrs : VkaxShellPtrs} {caps : VkaxShellCaps} (h : (P ⋆ Eq mR0) m)
    (h0 : VkaxShellBufsDescRoAt p ptrs caps mR0) : VkaxShellBufsDescRoAt p ptrs caps m := by
  have hm := fun {t : Ty} {a : BitVec 64} {v : Val t} (hl : loadVal mR0 t a = some v) =>
    vkax_load_from_eq h hl
  rcases h0 with ⟨p0, p1, p2, p3, p4, p5, p6, p7, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    hs, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19,
    l20, l21, l22, l23⟩
  exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, hs,
    hm l0, hm l1, hm l2, hm l3, hm l4, hm l5, hm l6, hm l7, hm l8, hm l9, hm l10, hm l11, hm l12,
    hm l13, hm l14, hm l15, hm l16, hm l17, hm l18, hm l19, hm l20, hm l21, hm l22, hm l23⟩

public theorem vkax_frame_eq_shellArrs {P : Mem 64 → Prop} {mR0 m : Mem 64} {ptrs : VkaxShellPtrs}
    {sh : VkabShellModel} (h : (P ⋆ Eq mR0) m) (h0 : VkaxShellArraysRoAt ptrs sh mR0) :
    VkaxShellArraysRoAt ptrs sh m := by
  have hm := fun {t : Ty} {a : BitVec 64} {v : Val t} (hl : loadVal mR0 t a = some v) =>
    vkax_load_from_eq h hl
  rcases h0 with ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, o0, o1, o2, o3,
    av, asu, acp, ak, app, apc, ae, ahe, al, af, ash, aso⟩
  refine ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, o0, o1, o2, o3, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rcases av i hi with ⟨b, l, pv⟩; exact ⟨b, hm l, vkax_frame_eq_stepVec3 h pv⟩
  · intro i hi; rcases asu i hi with ⟨hne, ps⟩; exact ⟨hne, vkax_frame_eq_surf h ps⟩
  · intro i hi; rcases acp i hi with ⟨b, pv, l⟩; exact ⟨b, vkax_frame_eq_stepVec3 h pv, hm l⟩
  · intro i hi; rcases ak i hi with ⟨b0, b1, l0, l1⟩; exact ⟨b0, b1, hm l0, hm l1⟩
  · intro i hi; rcases app i hi with ⟨b0, b1, l0, l1⟩; exact ⟨b0, b1, hm l0, hm l1⟩
  · intro i hi; rcases apc i hi with ⟨b0, b1, b2, b3, b4, b5, l0, l1, l2, l3, l4, l5⟩
    exact ⟨b0, b1, b2, b3, b4, b5, hm l0, hm l1, hm l2, hm l3, hm l4, hm l5⟩
  · intro i hi
    rcases ae i hi with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
      l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, fr, l13, l14⟩
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
      hm l0, hm l1, hm l2, hm l3, hm l4, hm l5, hm l6, hm l7, hm l8, hm l9, hm l10, hm l11, hm l12,
      ⟨vkax_frame_eq_stepVec3 h fr.1, vkax_frame_eq_stepVec3 h fr.2.1,
        vkax_frame_eq_stepVec3 h fr.2.2⟩,
      hm l13, hm l14⟩
  · intro i hi; rcases ahe i hi with ⟨b0, b1, b2, b3, b4, b5, b6, l0, l1, l2, l3, l4, l5, l6⟩
    exact ⟨b0, b1, b2, b3, b4, b5, b6, hm l0, hm l1, hm l2, hm l3, hm l4, hm l5, hm l6⟩
  · intro i hi; rcases al i hi with ⟨b0, b1, b2, b3, l0, l1, l2, l3⟩
    exact ⟨b0, b1, b2, b3, hm l0, hm l1, hm l2, hm l3⟩
  · intro i hi; rcases af i hi with ⟨b0, b1, b2, b3, b4, b5, b6, b7, l0, l1, l2, l3, l4, l5, l6, l7⟩
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, hm l0, hm l1, hm l2, hm l3, hm l4, hm l5, hm l6, hm l7⟩
  · intro i hi; rcases ash i hi with ⟨b0, b1, b2, b3, b4, l0, l1, l2, l3, l4⟩
    exact ⟨b0, b1, b2, b3, b4, hm l0, hm l1, hm l2, hm l3, hm l4⟩
  · intro i hi; rcases aso i hi with ⟨b0, b1, b2, l0, l1, l2⟩
    exact ⟨b0, b1, b2, hm l0, hm l1, hm l2⟩

public theorem vkax_wp_copy32 {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {outBPtr inBPtr arrOff i stride idxOff offIn offOut outArr inArr : BitVec 64}
    {oldVal val : BitVec 32} {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont ts}
    (hMul : i * stride = idxOff)
    (hMem : ((cell (t := i32) (outArr + idxOff + offOut) oldVal ⋆ P) ⋆ Eq mR0) m)
    (lo : loadVal mR0 i64 (outBPtr + arrOff) = some outArr)
    (li : loadVal mR0 i64 (inBPtr + arrOff) = some inArr)
    (lv : loadVal mR0 i32 (inArr + idxOff + offIn) = some val)
    (hk : ∀ m', ((cell (t := i32) (outArr + idxOff + offOut) val ⋆ P) ⋆ Eq mR0) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm arrOff, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm stride, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var inBPtr, Arg.imm arrOff, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm stride, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var p3.fst, Arg.imm offIn, ()) } fun p4 =>
       Expr.load i32 (Arg.var p4.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var p.fst, Arg.imm offOut, ()) } fun p =>
       Expr.store (Arg.var ld) (Arg.var p.fst) k) m := by
  subst hMul
  apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem lo)
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem li)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  apply vkax_wp_load32 (vkax_load_from_eq hMem lv)
  apply vkax_wp_add64; dsimp only [Arg.val]
  exact vkax_wp_store32_cell (fperm% hMem) fun m' hm' => hk m' (fperm% hm')

public theorem vkax_wp_copy32_0 {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {outBPtr inBPtr arrOff i stride idxOff outArr inArr : BitVec 64}
    {oldVal val : BitVec 32} {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont ts}
    (hMul : i * stride = idxOff)
    (hMem : ((cell (t := i32) (outArr + idxOff) oldVal ⋆ P) ⋆ Eq mR0) m)
    (lo : loadVal mR0 i64 (outBPtr + arrOff) = some outArr)
    (li : loadVal mR0 i64 (inBPtr + arrOff) = some inArr)
    (lv : loadVal mR0 i32 (inArr + idxOff) = some val)
    (hk : ∀ m', ((cell (t := i32) (outArr + idxOff) val ⋆ P) ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm arrOff, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm stride, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var inBPtr, Arg.imm arrOff, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm stride, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
       Expr.load i32 (Arg.var p3.fst) fun ld =>
       Expr.store (Arg.var ld) (Arg.var p.fst) k) m := by
  subst hMul
  apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem lo)
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem li)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  apply vkax_wp_load32 (vkax_load_from_eq hMem lv)
  exact vkax_wp_store32_cell (fperm% hMem) fun m' hm' => hk m' (fperm% hm')

public theorem vkax_wp_copy64 {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {outBPtr inBPtr arrOff i stride idxOff offIn offOut outArr inArr : BitVec 64}
    {oldVal val : BitVec 64} {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont ts}
    (hMul : i * stride = idxOff)
    (hMem : ((cell64 (outArr + idxOff + offOut) oldVal ⋆ P) ⋆ Eq mR0) m)
    (lo : loadVal mR0 i64 (outBPtr + arrOff) = some outArr)
    (li : loadVal mR0 i64 (inBPtr + arrOff) = some inArr)
    (lv : loadVal mR0 i64 (inArr + idxOff + offIn) = some val)
    (hk : ∀ m', ((cell64 (outArr + idxOff + offOut) val ⋆ P) ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm arrOff, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm stride, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var inBPtr, Arg.imm arrOff, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm stride, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var p3.fst, Arg.imm offIn, ()) } fun p4 =>
       Expr.load i64 (Arg.var p4.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var p.fst, Arg.imm offOut, ()) } fun p =>
       Expr.store (Arg.var ld) (Arg.var p.fst) k) m := by
  subst hMul
  apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem lo)
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem li)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv)
  apply vkax_wp_add64; dsimp only [Arg.val]
  exact vkax_wp_store64_cell (fperm% hMem) fun m' hm' => hk m' (fperm% hm')

public theorem vkax_wp_copy64_0 {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {outBPtr inBPtr arrOff i stride idxOff outArr inArr : BitVec 64}
    {oldVal val : BitVec 64} {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont ts}
    (hMul : i * stride = idxOff)
    (hMem : ((cell64 (outArr + idxOff) oldVal ⋆ P) ⋆ Eq mR0) m)
    (lo : loadVal mR0 i64 (outBPtr + arrOff) = some outArr)
    (li : loadVal mR0 i64 (inBPtr + arrOff) = some inArr)
    (lv : loadVal mR0 i64 (inArr + idxOff) = some val)
    (hk : ∀ m', ((cell64 (outArr + idxOff) val ⋆ P) ⋆ Eq mR0) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outBPtr, Arg.imm arrOff, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm stride, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var inBPtr, Arg.imm arrOff, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm stride, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) fun ld =>
       Expr.store (Arg.var ld) (Arg.var p.fst) k) m := by
  subst hMul
  apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem lo)
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 (vkax_load_from_eq hMem li)
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  apply vkax_wp_load64 (vkax_load_from_eq hMem lv)
  exact vkax_wp_store64_cell (fperm% hMem) fun m' hm' => hk m' (fperm% hm')

public theorem vkax_slotArray_uncons_at (stride : Nat) (S : BitVec 64 → Mem 64 → Prop)
    (base : BitVec 64) {k cap : Nat} {P : Mem 64 → Prop} {m : Mem 64} (hk : k < cap)
    (h : (S (base + BitVec.ofNat 64 (stride * k)) ⋆
          VkaxSlotArray stride S (base + BitVec.ofNat 64 (stride * (k + 1))) (cap - (k + 1)) ⋆
            P) m) :
    (VkaxSlotArray stride S (base + BitVec.ofNat 64 (stride * k)) (cap - k) ⋆ P) m := by
  rw [vkax_slotArray_cons_at stride S base hk]; fperm h

public theorem vkax_arraySlots_uncons_1_3 (base : BitVec 64) {k cap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (hk : k < cap)
    (h : ((fun mx => ∃ w, cell64 (base + BitVec.ofNat 64 (32 * k)) w mx) ⋆
          VkaxWord64Slots (base + BitVec.ofNat 64 (32 * k) + 8#64) 3 ⋆
          VkaxArraySlots 4 (base + BitVec.ofNat 64 (32 * (k + 1))) (cap - (k + 1)) ⋆ P) m) :
    (VkaxArraySlots 4 (base + BitVec.ofNat 64 (32 * k)) (cap - k) ⋆ P) m := by
  rw [vkax_arraySlots_cons_at 4 base hk, vkax_word64Slots_4_split_1_3]; fperm h

public theorem vkax_arraySlots_uncons_3_1 (base : BitVec 64) {k cap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (hk : k < cap)
    (h : (VkaxWord64Slots (base + BitVec.ofNat 64 (32 * k)) 3 ⋆
          (fun mx => ∃ w, cell64 (base + BitVec.ofNat 64 (32 * k) + 24#64) w mx) ⋆
          VkaxArraySlots 4 (base + BitVec.ofNat 64 (32 * (k + 1))) (cap - (k + 1)) ⋆ P) m) :
    (VkaxArraySlots 4 (base + BitVec.ofNat 64 (32 * k)) (cap - k) ⋆ P) m := by
  rw [vkax_arraySlots_cons_at 4 base hk, vkax_word64Slots_4_split_3_1]; fperm h

public theorem vkax_surfSlots_uncons_at (base : BitVec 64) {k cap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (hk : k < cap)
    (h : (VkaxSurfSlot (base + BitVec.ofNat 64 (128 * k)) ⋆
          VkaxSurfSlots (base + BitVec.ofNat 64 (128 * (k + 1))) (cap - (k + 1)) ⋆ P) m) :
    (VkaxSurfSlots (base + BitVec.ofNat 64 (128 * k)) (cap - k) ⋆ P) m := by
  rw [vkax_surfSlots_cons_at base hk]; fperm h

/-! ## Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_word64Slots_2_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_word64Slots_4_split_1_3
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_word64Slots_4_split_3_1
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepVertAt_to_slots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepCtrlPtAt_to_slots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepKnotAt_to_slots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepPt2At_to_slots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepPcurveAt_to_slot
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepPcurveSlot_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_word64Slots_11_split
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepFrameAt_to_slots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepEdgeAt_to_slot
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepEdgeSlot_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepHeAt_to_slot
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepHeSlot_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepLoopAt_to_slot
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepLoopSlot_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_faceAt_to_slots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepShellAt_to_slot
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepShellSlot_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_stepSolidAt_to_slot
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_word64Slots_14_unpack
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_array_restore_words
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_array_restore_surf
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_array_restore_slot
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_shellGeomWritten_to_slots
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_bv64_mul_stride_var
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_eq_mat3
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_eq_stepVec3
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_eq_surf
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_eq_shellHdr
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_eq_shellBufs
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_frame_eq_shellArrs
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_copy32
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_copy32_0
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_copy64
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_wp_copy64_0
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_slotArray_uncons_at
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_arraySlots_uncons_1_3
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_arraySlots_uncons_3_1
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_surfSlots_uncons_at

end LeanQbe.T.Examples.BRep.Proofs
