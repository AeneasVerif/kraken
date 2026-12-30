/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Spec.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceEvalWp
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
# FrameCalc V2.10 Layer 4 Branch Splitter & Hermite-to-Bezier WP Proofs (`18`–`19`, 100% Tier-1)
  (`BRep/Proofs/VKernelSsiTraceSplitFitWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) WP proofs for Fns `18`–`19`:
18. `vkst_detect_branch_and_split_wp` (`brep_vkst_detect_branch_and_split`)
19. `vkst_fit_hermite_bezier_seg_wp` (`brep_vkst_fit_hermite_bezier_seg`)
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
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Array/Slot Helpers for `VkstSplitEvt` & `VkstTangentOut` -/

public theorem vkst_word64Slots_of_tangentOutAt {p : BitVec 64} {o : VkstTangentOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstTangentOutAt p o ⋆ R) m) :
    (VkstWord64Slots p 38 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  have h1 := vkst_word64Slots_of_cell64 (fperm% h0 : (cell64 p _ ⋆ _) m)
  have h2 := vkst_word64Slots_of_cell64 (fperm% h1 : (cell64 (p + 8#64) _ ⋆ _) m)
  have h3 := vkst_word64Slots_of_cell64 (fperm% h2 : (cell64 (p + 16#64) _ ⋆ _) m)
  have h4 := vkst_word64Slots_of_cell64 (fperm% h3 : (cell64 (p + 24#64) _ ⋆ _) m)
  have h5 := vkst_word64Slots_of_cell64 (fperm% h4 : (cell64 (p + 32#64) _ ⋆ _) m)
  have h6 := vkst_word64Slots_of_cell64 (fperm% h5 : (cell64 (p + 40#64) _ ⋆ _) m)
  have h7 := vkst_word64Slots_of_cell64 (fperm% h6 : (cell64 (p + 48#64) _ ⋆ _) m)
  have h8 := vkst_word64Slots_of_cell64 (fperm% h7 : (cell64 (p + 56#64) _ ⋆ _) m)
  have h9 := vkst_word64Slots_of_cell64 (fperm% h8 : (cell64 (p + 64#64) _ ⋆ _) m)
  have h10 := vkst_word64Slots_of_i128At (fperm% h9 : (VkstI128At (p + 72#64) _ ⋆ _) m)
  have h11 := vkst_word64Slots_of_cell64 (fperm% h10 : (cell64 (p + 88#64) _ ⋆ _) m)
  have h12 := vkst_word64Slots_of_cell64 (fperm% h11 : (cell64 (p + 96#64) _ ⋆ _) m)
  have h13 := vkst_word64Slots_of_cell64 (fperm% h12 : (cell64 (p + 104#64) _ ⋆ _) m)
  have s1 := vkst_word64Slots_append p 1 37
  have s2 := vkst_word64Slots_append (p + 8#64) 1 36
  have s3 := vkst_word64Slots_append (p + 16#64) 1 35
  have s4 := vkst_word64Slots_append (p + 24#64) 1 34
  have s5 := vkst_word64Slots_append (p + 32#64) 1 33
  have s6 := vkst_word64Slots_append (p + 40#64) 1 32
  have s7 := vkst_word64Slots_append (p + 48#64) 1 31
  have s8 := vkst_word64Slots_append (p + 56#64) 1 30
  have s9 := vkst_word64Slots_append (p + 64#64) 1 29
  have s10 := vkst_word64Slots_append (p + 72#64) 2 27
  have s11 := vkst_word64Slots_append (p + 88#64) 1 26
  have s12 := vkst_word64Slots_append (p + 96#64) 1 25
  have s13 := vkst_word64Slots_append (p + 104#64) 1 24
  simp only [BitVec.add_assoc] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
  change VkstWord64Slots (p + 8#64) 37 = (VkstWord64Slots (p + 8#64) 1 ⋆ VkstWord64Slots (p +
    16#64) 36) at s2
  change VkstWord64Slots (p + 16#64) 36 = (VkstWord64Slots (p + 16#64) 1 ⋆ VkstWord64Slots (p +
    24#64) 35) at s3
  change VkstWord64Slots (p + 24#64) 35 = (VkstWord64Slots (p + 24#64) 1 ⋆ VkstWord64Slots (p +
    32#64) 34) at s4
  change VkstWord64Slots (p + 32#64) 34 = (VkstWord64Slots (p + 32#64) 1 ⋆ VkstWord64Slots (p +
    40#64) 33) at s5
  change VkstWord64Slots (p + 40#64) 33 = (VkstWord64Slots (p + 40#64) 1 ⋆ VkstWord64Slots (p +
    48#64) 32) at s6
  change VkstWord64Slots (p + 48#64) 32 = (VkstWord64Slots (p + 48#64) 1 ⋆ VkstWord64Slots (p +
    56#64) 31) at s7
  change VkstWord64Slots (p + 56#64) 31 = (VkstWord64Slots (p + 56#64) 1 ⋆ VkstWord64Slots (p +
    64#64) 30) at s8
  change VkstWord64Slots (p + 64#64) 30 = (VkstWord64Slots (p + 64#64) 1 ⋆ VkstWord64Slots (p +
    72#64) 29) at s9
  change VkstWord64Slots (p + 72#64) 29 = (VkstWord64Slots (p + 72#64) 2 ⋆ VkstWord64Slots (p +
    88#64) 27) at s10
  change VkstWord64Slots (p + 88#64) 27 = (VkstWord64Slots (p + 88#64) 1 ⋆ VkstWord64Slots (p +
    96#64) 26) at s11
  change VkstWord64Slots (p + 96#64) 26 = (VkstWord64Slots (p + 96#64) 1 ⋆ VkstWord64Slots (p +
    104#64) 25) at s12
  change VkstWord64Slots (p + 104#64) 25 = (VkstWord64Slots (p + 104#64) 1 ⋆ VkstWord64Slots (p +
    112#64) 24) at s13
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]; fperm h13

public theorem vkst_splitEvtSlots_of_arrayAt (base : BitVec 64) (l : List VkstSplitEvtModel)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstSplitEvtArrayAt base l ⋆ R) m) :
    (VkstSplitEvtSlots base l.length ⋆ R) m := by
  induction l generalizing base R m with
  | nil => simpa [VkstSplitEvtArrayAt, VkstSplitEvtSlots] using hm
  | cons e rest ih =>
    simp only [VkstSplitEvtArrayAt, List.length_cons, VkstSplitEvtSlots] at hm ⊢
    obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, hC⟩, hRest⟩ :=
      sep_iff.mp (fperm% hm : (VkstSplitEvtAt base e ⋆ (VkstSplitEvtArrayAt (base + 32#64) rest ⋆
        R)) m)
    have hSub := ih (base + 32#64) hRest
    have h0 : (cell64 base (BitVec.ofNat 64 e.sampleIdx) ⋆
        cell64 (base + 8#64) (BitVec.ofNat 64 e.kind) ⋆
        cell64 (base + 16#64) (BitVec.ofNat 64 e.planeIdx) ⋆
        cell64 (base + 24#64) (BitVec.ofNat 64 e.pad) ⋆
        (VkstSplitEvtSlots (base + 32#64) rest.length ⋆ R)) m := by
      have := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hSub⟩; fperm this
    have h1 := vkst_word64Slots_of_cell64 (fperm% h0 : (cell64 base _ ⋆ _) m)
    have h2 := vkst_word64Slots_of_cell64 (fperm% h1 : (cell64 (base + 8#64) _ ⋆ _) m)
    have h3 := vkst_word64Slots_of_cell64 (fperm% h2 : (cell64 (base + 16#64) _ ⋆ _) m)
    have h4 := vkst_word64Slots_of_cell64 (fperm% h3 : (cell64 (base + 24#64) _ ⋆ _) m)
    have a1 := vkst_word64Slots_append base 1 3
    have a2 := vkst_word64Slots_append (base + 8#64) 1 2
    have a3 := vkst_word64Slots_append (base + 16#64) 1 1
    simp only [BitVec.add_assoc] at a2 a3
    change VkstWord64Slots (base + 8#64) 3 = (VkstWord64Slots (base + 8#64) 1 ⋆
      VkstWord64Slots (base + 16#64) 2) at a2
    change VkstWord64Slots (base + 16#64) 2 = (VkstWord64Slots (base + 16#64) 1 ⋆
      VkstWord64Slots (base + 24#64) 1) at a3
    rw [a1, a2, a3]; fperm h4

public theorem vkst_splitEvtSlots_append (base : BitVec 64) (a b : Nat) :
    VkstSplitEvtSlots base (a + b) =
      (VkstSplitEvtSlots base a ⋆ VkstSplitEvtSlots (base + BitVec.ofNat 64 (32 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkstSplitEvtSlots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkstSplitEvtSlots]
    rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * k) =
        base + BitVec.ofNat 64 (32 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkst_splitEvtArrayAt_append_one (base : BitVec 64) (l : List VkstSplitEvtModel)
    (e : VkstSplitEvtModel) :
    VkstSplitEvtArrayAt base (l ++ [e]) =
      (VkstSplitEvtArrayAt base l ⋆
       VkstSplitEvtAt (base + BitVec.ofNat 64 (32 * l.length)) e) := by
  induction l generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkstSplitEvtArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons hd tl ih =>
    simp only [List.cons_append, List.length_cons, VkstSplitEvtArrayAt]
    rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * tl.length) =
        base + BitVec.ofNat 64 (32 * (tl.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

#assert_std3 vkst_word64Slots_of_tangentOutAt
#assert_std3 vkst_splitEvtSlots_of_arrayAt
#assert_std3 vkst_splitEvtSlots_append
#assert_std3 vkst_splitEvtArrayAt_append_one

/-! ## 2. Function `19`: `brep_vkst_fit_hermite_bezier_seg` WP Proof -/

private theorem vkst_minmax4_step {a b : Int} (ha : vkstInI64 a) (hb : vkstInI64 b) :
    ((if (BitVec.ofInt 64 b).slt (BitVec.ofInt 64 a) then BitVec.ofInt 64 b else BitVec.ofInt 64 a)
      =
      BitVec.ofInt 64 (min a b)) ∧
    ((if (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) then BitVec.ofInt 64 b else BitVec.ofInt 64 a)
      =
      BitVec.ofInt 64 (max a b)) := by
  constructor
  · by_cases h : b < a
    · rw [ite_eq_left ((vkst_bv64_slt_iff hb ha).mpr h)]; congr 1; omega
    · rw [ite_eq_right (mt (vkst_bv64_slt_iff hb ha).mp h)]; congr 1; omega
  · by_cases h : a < b
    · rw [ite_eq_left ((vkst_bv64_slt_iff ha hb).mpr h)]; congr 1; omega
    · rw [ite_eq_right (mt (vkst_bv64_slt_iff ha hb).mp h)]; congr 1; omega

private theorem vkst_word64Slots_split20 (p : BitVec 64) :
    VkstWord64Slots p 20 =
      (VkstWord64Slots p 1 ⋆ VkstWord64Slots (p + 8#64) 1 ⋆
       VkstWord64Slots (p + 16#64) 1 ⋆ VkstWord64Slots (p + 24#64) 1 ⋆
       VkstWord64Slots (p + 32#64) 1 ⋆ VkstWord64Slots (p + 40#64) 1 ⋆
       VkstWord64Slots (p + 48#64) 1 ⋆ VkstWord64Slots (p + 56#64) 1 ⋆
       VkstWord64Slots (p + 64#64) 1 ⋆ VkstWord64Slots (p + 72#64) 1 ⋆
       VkstWord64Slots (p + 80#64) 1 ⋆ VkstWord64Slots (p + 88#64) 1 ⋆
       VkstWord64Slots (p + 96#64) 1 ⋆ VkstWord64Slots (p + 104#64) 1 ⋆
       VkstWord64Slots (p + 112#64) 1 ⋆ VkstWord64Slots (p + 120#64) 1 ⋆
       VkstWord64Slots (p + 128#64) 1 ⋆ VkstWord64Slots (p + 136#64) 1 ⋆
       VkstWord64Slots (p + 144#64) 1 ⋆ VkstWord64Slots (p + 152#64) 1) := by
  have s1 := vkst_word64Slots_append p 1 19
  have s2 := vkst_word64Slots_append (p + 8#64) 1 18
  have s3 := vkst_word64Slots_append (p + 16#64) 1 17
  have s4 := vkst_word64Slots_append (p + 24#64) 1 16
  have s5 := vkst_word64Slots_append (p + 32#64) 1 15
  have s6 := vkst_word64Slots_append (p + 40#64) 1 14
  have s7 := vkst_word64Slots_append (p + 48#64) 1 13
  have s8 := vkst_word64Slots_append (p + 56#64) 1 12
  have s9 := vkst_word64Slots_append (p + 64#64) 1 11
  have s10 := vkst_word64Slots_append (p + 72#64) 1 10
  have s11 := vkst_word64Slots_append (p + 80#64) 1 9
  have s12 := vkst_word64Slots_append (p + 88#64) 1 8
  have s13 := vkst_word64Slots_append (p + 96#64) 1 7
  have s14 := vkst_word64Slots_append (p + 104#64) 1 6
  have s15 := vkst_word64Slots_append (p + 112#64) 1 5
  have s16 := vkst_word64Slots_append (p + 120#64) 1 4
  have s17 := vkst_word64Slots_append (p + 128#64) 1 3
  have s18 := vkst_word64Slots_append (p + 136#64) 1 2
  have s19 := vkst_word64Slots_append (p + 144#64) 1 1
  simp only [BitVec.add_assoc] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19
  change VkstWord64Slots (p + 8#64) 19 = (VkstWord64Slots (p + 8#64) 1 ⋆ VkstWord64Slots (p +
    16#64) 18) at s2
  change VkstWord64Slots (p + 16#64) 18 = (VkstWord64Slots (p + 16#64) 1 ⋆ VkstWord64Slots (p +
    24#64) 17) at s3
  change VkstWord64Slots (p + 24#64) 17 = (VkstWord64Slots (p + 24#64) 1 ⋆ VkstWord64Slots (p +
    32#64) 16) at s4
  change VkstWord64Slots (p + 32#64) 16 = (VkstWord64Slots (p + 32#64) 1 ⋆ VkstWord64Slots (p +
    40#64) 15) at s5
  change VkstWord64Slots (p + 40#64) 15 = (VkstWord64Slots (p + 40#64) 1 ⋆ VkstWord64Slots (p +
    48#64) 14) at s6
  change VkstWord64Slots (p + 48#64) 14 = (VkstWord64Slots (p + 48#64) 1 ⋆ VkstWord64Slots (p +
    56#64) 13) at s7
  change VkstWord64Slots (p + 56#64) 13 = (VkstWord64Slots (p + 56#64) 1 ⋆ VkstWord64Slots (p +
    64#64) 12) at s8
  change VkstWord64Slots (p + 64#64) 12 = (VkstWord64Slots (p + 64#64) 1 ⋆ VkstWord64Slots (p +
    72#64) 11) at s9
  change VkstWord64Slots (p + 72#64) 11 = (VkstWord64Slots (p + 72#64) 1 ⋆ VkstWord64Slots (p +
    80#64) 10) at s10
  change VkstWord64Slots (p + 80#64) 10 = (VkstWord64Slots (p + 80#64) 1 ⋆ VkstWord64Slots (p +
    88#64) 9) at s11
  change VkstWord64Slots (p + 88#64) 9 = (VkstWord64Slots (p + 88#64) 1 ⋆ VkstWord64Slots (p +
    96#64) 8) at s12
  change VkstWord64Slots (p + 96#64) 8 = (VkstWord64Slots (p + 96#64) 1 ⋆ VkstWord64Slots (p +
    104#64) 7) at s13
  change VkstWord64Slots (p + 104#64) 7 = (VkstWord64Slots (p + 104#64) 1 ⋆ VkstWord64Slots (p +
    112#64) 6) at s14
  change VkstWord64Slots (p + 112#64) 6 = (VkstWord64Slots (p + 112#64) 1 ⋆ VkstWord64Slots (p +
    120#64) 5) at s15
  change VkstWord64Slots (p + 120#64) 5 = (VkstWord64Slots (p + 120#64) 1 ⋆ VkstWord64Slots (p +
    128#64) 4) at s16
  change VkstWord64Slots (p + 128#64) 4 = (VkstWord64Slots (p + 128#64) 1 ⋆ VkstWord64Slots (p +
    136#64) 3) at s17
  change VkstWord64Slots (p + 136#64) 3 = (VkstWord64Slots (p + 136#64) 1 ⋆ VkstWord64Slots (p +
    144#64) 2) at s18
  change VkstWord64Slots (p + 144#64) 2 = (VkstWord64Slots (p + 144#64) 1 ⋆ VkstWord64Slots (p +
    152#64) 1) at s19
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkst_bezier_in64_bounds (inp : VkstHermiteInModel) (hV : VkstHermiteInValid inp) :
    let b := vkstFitHermiteBezier inp
    let mnx := min (min (min b.b0x b.b1x) b.b2x) b.b3x
    let mny := min (min (min b.b0y b.b1y) b.b2y) b.b3y
    let mnz := min (min (min b.b0z b.b1z) b.b2z) b.b3z
    let mxx := max (max (max b.b0x b.b1x) b.b2x) b.b3x
    let mxy := max (max (max b.b0y b.b1y) b.b2y) b.b3y
    let mxz := max (max (max b.b0z b.b1z) b.b2z) b.b3z
    1 ≤ b.wDen ∧ b.wDen < 2 ^ 30 ∧
    (-(2 ^ 58 : Int) ≤ b.b0x ∧ b.b0x ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b0y ∧ b.b0y ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b0z ∧ b.b0z ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b1x ∧ b.b1x ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b1y ∧ b.b1y ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b1z ∧ b.b1z ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b2x ∧ b.b2x ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b2y ∧ b.b2y ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b2z ∧ b.b2z ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b3x ∧ b.b3x ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b3y ∧ b.b3y ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ b.b3z ∧ b.b3z ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ mnx ∧ mnx ≤ 2 ^ 58) ∧ (-(2 ^ 58 : Int) ≤ mxx ∧ mxx ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ mny ∧ mny ≤ 2 ^ 58) ∧ (-(2 ^ 58 : Int) ≤ mxy ∧ mxy ≤ 2 ^ 58) ∧
    (-(2 ^ 58 : Int) ≤ mnz ∧ mnz ≤ 2 ^ 58) ∧ (-(2 ^ 58 : Int) ≤ mxz ∧ mxz ≤ 2 ^ 58) ∧
    vkstInI64 b.minX ∧ vkstInI64 b.minY ∧ vkstInI64 b.minZ ∧
    vkstInI64 b.maxX ∧ vkstInI64 b.maxY ∧ vkstInI64 b.maxZ := by
  rcases hV with ⟨hq01, hq02, hq11, hq12, hcn1, hcn2, hcd1, hcd2,
    hx0, hy0, hz0, hx1, hy1, hz1, ht0x, ht0y, ht0z, ht1x, ht1y, ht1z, _, _⟩
  unfold vkstMaxQ at hq02 hq12; unfold vkstMaxCScale at hcn2 hcd2
  unfold vkstInScaledQ vkstCoordBound at hx0 hy0 hz0 hx1 hy1 hz1
  unfold vkstInGrad vkstGradBound at ht0x ht0y ht0z ht1x ht1y ht1z
  dsimp only [vkstFitHermiteBezier]
  have hwPos : 1 ≤ 3 * inp.p0.q * inp.p1.q * inp.cDen :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq01) hq11) hcd1
  have hwLt : 3 * inp.p0.q * inp.p1.q * inp.cDen < 2 ^ 30 := by
    have h1 := Nat.mul_le_mul (show 3 * inp.p0.q ≤ 768 by omega) hq12
    have h2 := Nat.mul_le_mul h1 hcd2; omega
  have hk0 : (0 : Int) ≤ (3 * inp.p1.q * inp.cDen : Nat) ∧
      ((3 * inp.p1.q * inp.cDen : Nat) : Int) ≤ 3 * 256 * 1024 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3) hq12) hcd2; omega
  have hk1 : (0 : Int) ≤ (3 * inp.p0.q * inp.cDen : Nat) ∧
      ((3 * inp.p0.q * inp.cDen : Nat) : Int) ≤ 3 * 256 * 1024 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3) hq02) hcd2; omega
  have hkt : (0 : Int) ≤ (inp.p0.q * inp.p1.q * inp.cNum : Nat) ∧
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) ≤ 256 * 256 * 1024 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hq02 hq12) hcn2; omega
  have hB0 : ∀ {x : Int}, -(16384 * (inp.p0.q : Int)) ≤ x ∧ x ≤ 16384 * (inp.p0.q : Int) →
      -(2 ^ 45 : Int) ≤ ((3 * inp.p1.q * inp.cDen : Nat) : Int) * x ∧
      ((3 * inp.p1.q * inp.cDen : Nat) : Int) * x ≤ 2 ^ 45 := fun {x} hx => by
    have := vkst_int_mul_bound (a := ((3 * inp.p1.q * inp.cDen : Nat) : Int)) (b := x)
      (A := 2 ^ 20) (B := 2 ^ 23) (by omega) (by omega); omega
  have hB3 : ∀ {x : Int}, -(16384 * (inp.p1.q : Int)) ≤ x ∧ x ≤ 16384 * (inp.p1.q : Int) →
      -(2 ^ 45 : Int) ≤ ((3 * inp.p0.q * inp.cDen : Nat) : Int) * x ∧
      ((3 * inp.p0.q * inp.cDen : Nat) : Int) * x ≤ 2 ^ 45 := fun {x} hx => by
    have := vkst_int_mul_bound (a := ((3 * inp.p0.q * inp.cDen : Nat) : Int)) (b := x)
      (A := 2 ^ 20) (B := 2 ^ 23) (by omega) (by omega); omega
  have hT : ∀ {t : Int}, -268435456 ≤ t ∧ t ≤ 268435456 →
      -(2 ^ 56 : Int) ≤ ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * t ∧
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * t ≤ 2 ^ 56 := fun {t} ht => by
    have := vkst_int_mul_bound (a := ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int)) (b := t)
      (A := 2 ^ 27) (B := 2 ^ 28) (by omega) (by omega); omega
  have hb0x := hB0 hx0; have hb0y := hB0 hy0; have hb0z := hB0 hz0
  have hb3x := hB3 hx1; have hb3y := hB3 hy1; have hb3z := hB3 hz1
  have ht0x' := hT ht0x; have ht0y' := hT ht0y; have ht0z' := hT ht0z
  have ht1x' := hT ht1x; have ht1y' := hT ht1y; have ht1z' := hT ht1z
  have hFdivB : ∀ {a : Int} {d : Nat}, -(2 ^ 58 : Int) ≤ a ∧ a ≤ 2 ^ 58 → 1 ≤ d →
      vkstInI64 (vkstFloorDivU64 a d) ∧ vkstInI64 (vkstCeilDivU64 a d) := by
    intro a d ha hd
    have hfl : ∀ x : Int, -(2 ^ 58 : Int) ≤ x ∧ x ≤ (2 ^ 58 : Int) →
        -(2 ^ 59 : Int) ≤ vkstFloorDivU64 x d ∧ vkstFloorDivU64 x d ≤ (2 ^ 59 : Int) := by
      intro x hx
      unfold vkstFloorDivU64
      split
      · have h0 : (0 : Int) ≤ ((x.toNat / d : Nat) : Int) := Int.natCast_nonneg _
        have h1 : ((x.toNat / d : Nat) : Int) ≤ (x.toNat : Int) :=
          Int.ofNat_le.mpr (Nat.div_le_self x.toNat d)
        have h2 : (x.toNat : Int) = x := Int.toNat_of_nonneg ‹_›
        change -(2 ^ 59 : Int) ≤ ((x.toNat / d : Nat) : Int) ∧
          ((x.toNat / d : Nat) : Int) ≤ (2 ^ 59 : Int); omega
      · have h1N : ((-x).toNat + d - 1) / d ≤ (-x).toNat + 1 :=
          Nat.div_le_of_le_mul (by
            have hmul := Nat.mul_le_mul_left (-x).toNat hd
            rw [Nat.mul_one] at hmul
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d (-x).toNat]; omega)
        have h0 : (0 : Int) ≤ ((((-x).toNat + d - 1) / d : Nat) : Int) := Int.natCast_nonneg _
        have h1 : ((((-x).toNat + d - 1) / d : Nat) : Int) ≤ (((-x).toNat + 1 : Nat) : Int) :=
          Int.ofNat_le.mpr h1N
        have h2 : ((-x).toNat : Int) = -x := Int.toNat_of_nonneg (by omega)
        change -(2 ^ 59 : Int) ≤ -(((((-x).toNat + d - 1) / d : Nat) : Int)) ∧
          -(((((-x).toNat + d - 1) / d : Nat) : Int)) ≤ (2 ^ 59 : Int)
        rw [Int.natCast_add, Int.natCast_one] at h1; omega
    have h1 := hfl a ha
    have h2 := hfl (-a) ⟨by omega, by omega⟩
    unfold vkstCeilDivU64
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hfx := hFdivB (a := min (min (min (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.xQ)
    (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.xQ +
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t0x))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.xQ -
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t1x))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.xQ)) (by omega) hwPos
  have hfy := hFdivB (a := min (min (min (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.yQ)
    (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.yQ +
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t0y))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.yQ -
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t1y))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.yQ)) (by omega) hwPos
  have hfz := hFdivB (a := min (min (min (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.zQ)
    (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.zQ +
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t0z))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.zQ -
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t1z))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.zQ)) (by omega) hwPos
  have hcx := hFdivB (a := max (max (max (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.xQ)
    (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.xQ +
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t0x))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.xQ -
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t1x))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.xQ)) (by omega) hwPos
  have hcy := hFdivB (a := max (max (max (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.yQ)
    (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.yQ +
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t0y))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.yQ -
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t1y))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.yQ)) (by omega) hwPos
  have hcz := hFdivB (a := max (max (max (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.zQ)
    (((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.zQ +
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t0z))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.zQ -
      ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t1z))
    (((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.zQ)) (by omega) hwPos
  refine ⟨hwPos, hwLt, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    hfx.1, hfy.1, hfz.1, hcx.2, hcy.2, hcz.2⟩

private theorem vkst_sf_add64_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var a, .var b, ()) } k) m := hk

private theorem vkst_sf_sub64_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .sub i64, args := (.var a, .var b, ()) } k) m := hk

private theorem vkst_sf_mul64_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (.var a, .var b, ()) } k) m := hk

private theorem vkst_sf_mul64_iv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (.imm a, .var b, ()) } k) m := hk

private theorem vkst_sf_store64_p {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (.store (t := i64) (.var v) (.var a) k) m := ⟨hok, hk⟩

private theorem vkst_sf_store64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v base off : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 (base + off)) (hk : wp Γ Q X k (storeMem m i64 (base + off) v)) :
    wp Γ Q X (.let_ (Op.mk (OpCode.add i64) (.var base, .imm off, ())) fun p =>
      .store (t := i64) (.var v) (.var p.1) k) m := ⟨hok, hk⟩

private theorem vkst_sf_store64_imm_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem
  64}
    {v base off : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 (base + off)) (hk : wp Γ Q X k (storeMem m i64 (base + off) v)) :
    wp Γ Q X (.let_ (Op.mk (OpCode.add i64) (.var base, .imm off, ())) fun p =>
      .store (t := i64) (.imm v) (.var p.1) k) m := ⟨hok, hk⟩

private theorem vkst_sf_fdiv_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hFdiv : Γ.Has "brep_vkst_floor_div_u64" vkstFloorDivU64Spec)
    {a : Int} {w : Nat} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha : -(2 ^ 58 : Int) ≤ a ∧ a ≤ 2 ^ 58) (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 30)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (vkstFloorDivU64 a w), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "brep_vkst_floor_div_u64"
      (.var (BitVec.ofInt 64 a), .var (BitVec.ofNat 64 w), ()) k) m := by
  apply wp_call_of_spec; apply hFdiv
  dsimp only [vals, Arg.val, vkstFloorDivU64Spec]
  rw [vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofInt_toInt ⟨by omega, by omega⟩]
  exact ⟨by omega, by omega, by omega, by omega, hk⟩

private theorem vkst_sf_sub0_iv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (-a), ())) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.sub i64) (.imm 0, .var (BitVec.ofInt 64 a), ())) k) m := by
  have h : (0 : BitVec 64) - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := vkst_bv64_neg_ofInt a
  change wp Γ Q X (k ((0 : BitVec 64) - BitVec.ofInt 64 a, ())) m; rwa [h]

private theorem vkst_wp_min_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha : vkstInI64 a) (hb : vkstInI64 b)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (min a b), ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil)
      (fun J => .let_ (Op.mk (OpCode.cmp .slt i64 .bool rfl)
          (.var (BitVec.ofInt 64 b), .var (BitVec.ofInt 64 a), ())) fun c =>
        .jnz (.var c.1) (.jump J.1 (.var (BitVec.ofInt 64 b), ()))
          (.jump J.1 (.var (BitVec.ofInt 64 a), ())))) m := by
  apply wp_join_group (ts := [i64]) (P := fun (r, ()) ml => m = ml ∧ r = BitVec.ofInt 64 (min a b))
  · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hk
  · intro _ hJ
    dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
    refine ⟨fun h => hJ _ m ⟨rfl, by have := (vkst_bv64_slt_iff hb ha).mp h; congr 1; omega⟩,
            fun h => hJ _ m ⟨rfl, by
              have := mt (vkst_bv64_slt_iff hb ha).mpr (by rw [h]; decide); congr 1; omega⟩⟩

private theorem vkst_wp_max_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha : vkstInI64 a) (hb : vkstInI64 b)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (max a b), ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil)
      (fun J => .let_ (Op.mk (OpCode.cmp .sgt i64 .bool rfl)
          (.var (BitVec.ofInt 64 b), .var (BitVec.ofInt 64 a), ())) fun c =>
        .jnz (.var c.1) (.jump J.1 (.var (BitVec.ofInt 64 b), ()))
          (.jump J.1 (.var (BitVec.ofInt 64 a), ())))) m := by
  apply wp_join_group (ts := [i64]) (P := fun (r, ()) ml => m = ml ∧ r = BitVec.ofInt 64 (max a b))
  · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hk
  · intro _ hJ
    dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
    refine ⟨fun h => hJ _ m ⟨rfl, by have := (vkst_bv64_slt_iff ha hb).mp h; congr 1; omega⟩,
            fun h => hJ _ m ⟨rfl, by
              have := mt (vkst_bv64_slt_iff ha hb).mpr (by rw [h]; decide); congr 1; omega⟩⟩

private theorem vkst_wp_zero3_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {x y z : Int} {k : Expr Val Cont [i64]}
    (hx : vkstInI64 x) (hy : vkstInI64 y) (hz : vkstInI64 z)
    (hFail : x = 0 ∧ y = 0 ∧ z = 0 → Q (3#64, ()) m)
    (hOk : ¬ (x = 0 ∧ y = 0 ∧ z = 0) → wp Γ Q X k m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => k) Blocks.nil)
      (fun J =>
        .let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var (BitVec.ofInt 64 x), .imm 0,
          ())) fun cx =>
        .jnz (.var cx.1)
          (.let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var (BitVec.ofInt 64 y), .imm 0,
            ())) fun cy =>
           .jnz (.var cy.1)
             (.let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var (BitVec.ofInt 64 z), .imm 0,
               ())) fun cz =>
              .jnz (.var cz.1) (.ret (.imm 3, ())) (.jump J.1 ()))
             (.jump J.1 ()))
          (.jump J.1 ()))) m := by
  apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ (x = 0 ∧ y = 0 ∧ z = 0))
  · rintro _ ⟨⟩ _ ⟨rfl, hne⟩; exact hOk hne
  · intro _ hJ
    have eq0 : ∀ {v : Int}, vkstInI64 v → (BitVec.ofInt 64 v = (0 : BitVec 64) ↔ v = 0) :=
      fun hv => vkst_bv64_ofInt_eq_iff (b := 0) hv ⟨by decide, by decide⟩
    dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
    refine ⟨fun hx0 => ⟨fun hy0 => ⟨fun hz0 => ?_, fun hzn => ?_⟩, fun hyn => ?_⟩, fun hxn => ?_⟩
    · exact hFail ⟨(eq0 hx).mp (of_decide_eq_true hx0),
        (eq0 hy).mp (of_decide_eq_true hy0), (eq0 hz).mp (of_decide_eq_true hz0)⟩
    · exact hJ () m ⟨rfl, fun ⟨_, _, h⟩ => of_decide_eq_false hzn ((eq0 hz).mpr h)⟩
    · exact hJ () m ⟨rfl, fun ⟨_, h, _⟩ => of_decide_eq_false hyn ((eq0 hy).mpr h)⟩
    · exact hJ () m ⟨rfl, fun ⟨h, _, _⟩ => of_decide_eq_false hxn ((eq0 hx).mpr h)⟩

private theorem vkst_fit_coeffs_bv {q0 q1 cn cd : Nat}
    (hq0 : q0 ≤ 256) (hq1 : q1 ≤ 256) (hcn : cn ≤ 1024) (hcd : cd ≤ 1024) :
    (3 : BitVec 64) * BitVec.ofNat 64 q0 * BitVec.ofNat 64 q1 * BitVec.ofNat 64 cd =
      BitVec.ofNat 64 (3 * q0 * q1 * cd) ∧
    (3 : BitVec 64) * BitVec.ofNat 64 q1 * BitVec.ofNat 64 cd =
      BitVec.ofInt 64 ((3 * q1 * cd : Nat) : Int) ∧
    (3 : BitVec 64) * BitVec.ofNat 64 q0 * BitVec.ofNat 64 cd =
      BitVec.ofInt 64 ((3 * q0 * cd : Nat) : Int) ∧
    BitVec.ofNat 64 q0 * BitVec.ofNat 64 q1 * BitVec.ofNat 64 cn =
      BitVec.ofInt 64 ((q0 * q1 * cn : Nat) : Int) := by
  have hq0N := vkst_bv64_ofNat_toNat (n := q0) (by omega)
  have hq1N := vkst_bv64_ofNat_toNat (n := q1) (by omega)
  have hcnN := vkst_bv64_ofNat_toNat (n := cn) (by omega)
  have hcdN := vkst_bv64_ofNat_toNat (n := cd) (by omega)
  have h3q0q1 : 3 * q0 * q1 ≤ 3 * 256 * 256 := Nat.mul_le_mul (by omega) hq1
  have h3q0q1cd : 3 * q0 * q1 * cd ≤ 3 * 256 * 256 * 1024 := Nat.mul_le_mul h3q0q1 hcd
  have h3q1cd : 3 * q1 * cd ≤ 3 * 256 * 1024 := Nat.mul_le_mul (by omega) hcd
  have h3q0cd : 3 * q0 * cd ≤ 3 * 256 * 1024 := Nat.mul_le_mul (by omega) hcd
  have hq0q1 : q0 * q1 ≤ 256 * 256 := Nat.mul_le_mul hq0 hq1
  have hq0q1cn : q0 * q1 * cn ≤ 256 * 256 * 1024 := Nat.mul_le_mul hq0q1 hcn
  have h3N : (3 : BitVec 64).toNat = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, hq0N, hq1N, hcdN, h3N]
    rw [vkst_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (a := 3 * q0) (by omega),
      Nat.mod_eq_of_lt (a := 3 * q0 * q1) (by omega),
      Nat.mod_eq_of_lt (a := 3 * q0 * q1 * cd) (by omega)]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, hq1N, hcdN, h3N, BitVec.toNat_ofInt]
    rw [Nat.mod_eq_of_lt (a := 3 * q1) (by omega),
      Nat.mod_eq_of_lt (a := 3 * q1 * cd) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, hq0N, hcdN, h3N, BitVec.toNat_ofInt]
    rw [Nat.mod_eq_of_lt (a := 3 * q0) (by omega),
      Nat.mod_eq_of_lt (a := 3 * q0 * cd) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, hq0N, hq1N, hcnN, BitVec.toNat_ofInt]
    rw [Nat.mod_eq_of_lt (a := q0 * q1) (by omega),
      Nat.mod_eq_of_lt (a := q0 * q1 * cn) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private theorem vkst_bezier_store20 {pOut : BitVec 64} {b : VkstBezierOutModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hSlots : (VkstWord64Slots pOut 20 ⋆ R) m)
    (hb0x : vkstInI64 b.b0x) (hb0y : vkstInI64 b.b0y) (hb0z : vkstInI64 b.b0z)
    (hb1x : vkstInI64 b.b1x) (hb1y : vkstInI64 b.b1y) (hb1z : vkstInI64 b.b1z)
    (hb2x : vkstInI64 b.b2x) (hb2y : vkstInI64 b.b2y) (hb2z : vkstInI64 b.b2z)
    (hb3x : vkstInI64 b.b3x) (hb3y : vkstInI64 b.b3y) (hb3z : vkstInI64 b.b3z)
    (hw : b.wDen < 2 ^ 64)
    (hmnx : vkstInI64 b.minX) (hmny : vkstInI64 b.minY) (hmnz : vkstInI64 b.minZ)
    (hmxx : vkstInI64 b.maxX) (hmxy : vkstInI64 b.maxY) (hmxz : vkstInI64 b.maxZ)
    (hpad : b.pad = 0) :
    let m1 := storeMem m i64 pOut (BitVec.ofInt 64 b.b0x)
    let m2 := storeMem m1 i64 (pOut + 8#64) (BitVec.ofInt 64 b.b0y)
    let m3 := storeMem m2 i64 (pOut + 16#64) (BitVec.ofInt 64 b.b0z)
    let m4 := storeMem m3 i64 (pOut + 24#64) (BitVec.ofInt 64 b.b1x)
    let m5 := storeMem m4 i64 (pOut + 32#64) (BitVec.ofInt 64 b.b1y)
    let m6 := storeMem m5 i64 (pOut + 40#64) (BitVec.ofInt 64 b.b1z)
    let m7 := storeMem m6 i64 (pOut + 48#64) (BitVec.ofInt 64 b.b2x)
    let m8 := storeMem m7 i64 (pOut + 56#64) (BitVec.ofInt 64 b.b2y)
    let m9 := storeMem m8 i64 (pOut + 64#64) (BitVec.ofInt 64 b.b2z)
    let m10 := storeMem m9 i64 (pOut + 72#64) (BitVec.ofInt 64 b.b3x)
    let m11 := storeMem m10 i64 (pOut + 80#64) (BitVec.ofInt 64 b.b3y)
    let m12 := storeMem m11 i64 (pOut + 88#64) (BitVec.ofInt 64 b.b3z)
    let m13 := storeMem m12 i64 (pOut + 96#64) (BitVec.ofNat 64 b.wDen)
    let m14 := storeMem m13 i64 (pOut + 104#64) (BitVec.ofInt 64 b.minX)
    let m15 := storeMem m14 i64 (pOut + 112#64) (BitVec.ofInt 64 b.minY)
    let m16 := storeMem m15 i64 (pOut + 120#64) (BitVec.ofInt 64 b.minZ)
    let m17 := storeMem m16 i64 (pOut + 128#64) (BitVec.ofInt 64 b.maxX)
    let m18 := storeMem m17 i64 (pOut + 136#64) (BitVec.ofInt 64 b.maxY)
    let m19 := storeMem m18 i64 (pOut + 144#64) (BitVec.ofInt 64 b.maxZ)
    let m20 := storeMem m19 i64 (pOut + 152#64) (0 : BitVec 64)
    storeOk m i64 pOut ∧ storeOk m1 i64 (pOut + 8#64) ∧ storeOk m2 i64 (pOut + 16#64) ∧
    storeOk m3 i64 (pOut + 24#64) ∧ storeOk m4 i64 (pOut + 32#64) ∧ storeOk m5 i64 (pOut + 40#64) ∧
    storeOk m6 i64 (pOut + 48#64) ∧ storeOk m7 i64 (pOut + 56#64) ∧ storeOk m8 i64 (pOut + 64#64) ∧
    storeOk m9 i64 (pOut + 72#64) ∧ storeOk m10 i64 (pOut + 80#64) ∧ storeOk m11 i64 (pOut +
      88#64) ∧
    storeOk m12 i64 (pOut + 96#64) ∧ storeOk m13 i64 (pOut + 104#64) ∧ storeOk m14 i64 (pOut +
      112#64) ∧
    storeOk m15 i64 (pOut + 120#64) ∧ storeOk m16 i64 (pOut + 128#64) ∧ storeOk m17 i64 (pOut +
      136#64) ∧
    storeOk m18 i64 (pOut + 144#64) ∧ storeOk m19 i64 (pOut + 152#64) ∧
    (VkstBezierOutAt pOut b ⋆ R) m20 := by
  rw [vkst_word64Slots_split20 pOut] at hSlots
  obtain ⟨ok0, m1⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b0x) (fperm% hSlots :
    (VkstWord64Slots pOut 1 ⋆ _) _)
  obtain ⟨ok1, m2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b0y) (fperm% m1 :
    (VkstWord64Slots (pOut + 8#64) 1 ⋆ _) _)
  obtain ⟨ok2, m3⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b0z) (fperm% m2 :
    (VkstWord64Slots (pOut + 16#64) 1 ⋆ _) _)
  obtain ⟨ok3, m4⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b1x) (fperm% m3 :
    (VkstWord64Slots (pOut + 24#64) 1 ⋆ _) _)
  obtain ⟨ok4, m5⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b1y) (fperm% m4 :
    (VkstWord64Slots (pOut + 32#64) 1 ⋆ _) _)
  obtain ⟨ok5, m6⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b1z) (fperm% m5 :
    (VkstWord64Slots (pOut + 40#64) 1 ⋆ _) _)
  obtain ⟨ok6, m7⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b2x) (fperm% m6 :
    (VkstWord64Slots (pOut + 48#64) 1 ⋆ _) _)
  obtain ⟨ok7, m8⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b2y) (fperm% m7 :
    (VkstWord64Slots (pOut + 56#64) 1 ⋆ _) _)
  obtain ⟨ok8, m9⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b2z) (fperm% m8 :
    (VkstWord64Slots (pOut + 64#64) 1 ⋆ _) _)
  obtain ⟨ok9, m10⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b3x) (fperm% m9 :
    (VkstWord64Slots (pOut + 72#64) 1 ⋆ _) _)
  obtain ⟨ok10, m11⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b3y) (fperm% m10 :
    (VkstWord64Slots (pOut + 80#64) 1 ⋆ _) _)
  obtain ⟨ok11, m12⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.b3z) (fperm% m11 :
    (VkstWord64Slots (pOut + 88#64) 1 ⋆ _) _)
  obtain ⟨ok12, m13⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 b.wDen) (fperm% m12 :
    (VkstWord64Slots (pOut + 96#64) 1 ⋆ _) _)
  obtain ⟨ok13, m14⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.minX) (fperm% m13 :
    (VkstWord64Slots (pOut + 104#64) 1 ⋆ _) _)
  obtain ⟨ok14, m15⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.minY) (fperm% m14 :
    (VkstWord64Slots (pOut + 112#64) 1 ⋆ _) _)
  obtain ⟨ok15, m16⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.minZ) (fperm% m15 :
    (VkstWord64Slots (pOut + 120#64) 1 ⋆ _) _)
  obtain ⟨ok16, m17⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.maxX) (fperm% m16 :
    (VkstWord64Slots (pOut + 128#64) 1 ⋆ _) _)
  obtain ⟨ok17, m18⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.maxY) (fperm% m17 :
    (VkstWord64Slots (pOut + 136#64) 1 ⋆ _) _)
  obtain ⟨ok18, m19⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 b.maxZ) (fperm% m18 :
    (VkstWord64Slots (pOut + 144#64) 1 ⋆ _) _)
  obtain ⟨ok19, m20⟩ := vkst_word64Slots_one_store (0 : BitVec 64) (fperm% m19 : (VkstWord64Slots
    (pOut + 152#64) 1 ⋆ _) _)
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15,
    ok16, ok17, ok18, ok19, ?_⟩
  obtain ⟨ma, mb, hu, hdj, hC, hR⟩ := sep_iff.mp
    (fperm% m20 : ((cell64 pOut _ ⋆ cell64 (pOut + 8#64) _ ⋆
      cell64 (pOut + 16#64) _ ⋆ cell64 (pOut + 24#64) _ ⋆
      cell64 (pOut + 32#64) _ ⋆ cell64 (pOut + 40#64) _ ⋆
      cell64 (pOut + 48#64) _ ⋆ cell64 (pOut + 56#64) _ ⋆
      cell64 (pOut + 64#64) _ ⋆ cell64 (pOut + 72#64) _ ⋆
      cell64 (pOut + 80#64) _ ⋆ cell64 (pOut + 88#64) _ ⋆
      cell64 (pOut + 96#64) _ ⋆ cell64 (pOut + 104#64) _ ⋆
      cell64 (pOut + 112#64) _ ⋆ cell64 (pOut + 120#64) _ ⋆
      cell64 (pOut + 128#64) _ ⋆ cell64 (pOut + 136#64) _ ⋆
      cell64 (pOut + 144#64) _ ⋆ cell64 (pOut + 152#64) _) ⋆ R) _)
  exact sep_iff.mpr ⟨ma, mb, hu, hdj,
    ⟨hb0x, hb0y, hb0z, hb1x, hb1y, hb1z, hb2x, hb2y, hb2z, hb3x, hb3y, hb3z,
     hw, hmnx, hmny, hmnz, hmxx, hmxy, hmxz, by rw [hpad]; decide, by rw [hpad]; exact hC⟩, hR⟩

/-- 19. `brep_vkst_fit_hermite_bezier_seg` [EXPORT]: exact Hermite-to-Bezier fitter WP. -/
public theorem vkst_fit_hermite_bezier_seg_wp (Γ : Env)
    (hFdiv : Γ.Has "brep_vkst_floor_div_u64" vkstFloorDivU64Spec) :
    ∀ xs m Q X, vkstFitHermiteBezierSegSpec xs m Q X →
      Func.wp Γ brep_vkst_fit_hermite_bezier_seg.body xs m Q X := by
  dsimp [brep_vkst_fit_hermite_bezier_seg, vkstFitHermiteBezierSegSpec]
  rintro ⟨pInp, pOut, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pInp = 0#64 ∨ pOut = 0#64
  · rw [ite_eq_left hNull] at hPre
    unfold Func.wp brep_vkst_fit_hermite_bezier_seg_body
    rcases hNull with rfl | rfl <;> sym => fsteps_nogrp
  · rw [ite_eq_right hNull] at hPre
    obtain ⟨inp, R, mR, hRmR, hInpRo, hMem, hDisj⟩ := hPre
    have hHold : VkstHold (
        (VkstHermiteInValid inp ∧
          ∀ m', (VkstBezierOutAt pOut (vkstFitHermiteBezier inp) ⋆ R) m' → Q (1#64, ()) m') ∨
        (¬ VkstHermiteInValid inp ∧ Q (3#64, ()) m)) := ⟨hDisj⟩
    clear hDisj
    have hFail3 : VkstHold (¬ VkstHermiteInValid inp → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val.elim (fun h => absurd h.1 hN) (fun h => h.2)⟩
    have hLiftRo : ∀ {t a v}, loadVal mR t a = some v → loadVal m t a = some v := fun hld =>
      loadVal_frame (fperm% hMem : (Eq mR ⋆ VkstWord64Slots pOut 20) m) hld
    have hSlotsR : (VkstWord64Slots pOut 20 ⋆ R) m := by
      obtain ⟨m1, m2, hu, hdj, hS, rfl⟩ := sep_iff.mp hMem
      exact sep_iff.mpr ⟨m1, mR, hu, hdj, hS, hRmR⟩
    rcases hInpRo with ⟨ht0xR, ht0yR, ht0zR, _, ht1xR, ht1yR, ht1zR, hcn64, hcd64, _,
      ⟨hx0R, hy0R, hz0R, hq064, lx0, ly0, lz0, lq0⟩, lt0x, lt0y, lt0z, _,
      ⟨hx1R, hy1R, hz1R, hq164, lx1, ly1, lz1, lq1⟩, lt1x, lt1y, lt1z, lcn, lcd, _⟩
    have hq0N := vkst_bv64_ofNat_toNat hq064
    have hq1N := vkst_bv64_ofNat_toNat hq164
    have hcnN := vkst_bv64_ofNat_toNat hcn64
    have hcdN := vkst_bv64_ofNat_toNat hcd64
    have hOff : ∀ a b : BitVec 64, pInp + a + b = pInp + (a + b) := fun a b => BitVec.add_assoc ..
    unfold Func.wp brep_vkst_fit_hermite_bezier_seg_body
    sym =>
      fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lq0)
      fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo (by simpa [hOff] using lq1))
      fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lcn)
      fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lcd)
      fsteps_nogrp
      · ftactic =>
          have h0 : inp.p0.q = 0 := by
            have := congrArg BitVec.toNat hc; rw [hq0N] at this; exact this
          exact hFail3.val fun h => by have := h.1; omega
      · ftactic =>
          rw [Nat.mod_eq_of_lt hq064, show (256 : BitVec 64).toNat = 256 from rfl] at hc
          exact hFail3.val fun h => by have := h.2.1; unfold vkstMaxQ at this; omega
      · ftactic =>
          have h0 : inp.p1.q = 0 := by
            have := congrArg BitVec.toNat hc; rw [hq1N] at this; exact this
          exact hFail3.val fun h => by have := h.2.2.1; omega
      · ftactic =>
          rw [Nat.mod_eq_of_lt hq164, show (256 : BitVec 64).toNat = 256 from rfl] at hc
          exact hFail3.val fun h => by have := h.2.2.2.1; unfold vkstMaxQ at this; omega
      · ftactic =>
          have h0 : inp.cNum = 0 := by
            have := congrArg BitVec.toNat hc; rw [hcnN] at this; exact this
          exact hFail3.val fun h => by have := h.2.2.2.2.1; omega
      · ftactic =>
          rw [Nat.mod_eq_of_lt hcn64, show (1024 : BitVec 64).toNat = 1024 from rfl] at hc
          exact hFail3.val fun h => by have := h.2.2.2.2.2.1; unfold vkstMaxCScale at this; omega
      · ftactic =>
          have h0 : inp.cDen = 0 := by
            have := congrArg BitVec.toNat hc; rw [hcdN] at this; exact this
          exact hFail3.val fun h => by have := h.2.2.2.2.2.2.1; omega
      · ftactic =>
          rw [Nat.mod_eq_of_lt hcd64, show (1024 : BitVec 64).toNat = 1024 from rfl] at hc
          exact hFail3.val fun h => by
            have := h.2.2.2.2.2.2.2.1; unfold vkstMaxCScale at this; omega
      · ftactic =>
          rename_i hq0Ne hq0Le hq1Ne hq1Le hcnNe hcnLe hcdNe
          have hq01 : 1 ≤ inp.p0.q := by
            have : inp.p0.q ≠ 0 := fun hz => hq0Ne (by rw [hz]; rfl); omega
          have hq02 : inp.p0.q ≤ vkstMaxQ := by
            rw [Nat.mod_eq_of_lt hq064, show (256 : BitVec 64).toNat = 256 from rfl] at hq0Le
            unfold vkstMaxQ; omega
          have hq11 : 1 ≤ inp.p1.q := by
            have : inp.p1.q ≠ 0 := fun hz => hq1Ne (by rw [hz]; rfl); omega
          have hq12 : inp.p1.q ≤ vkstMaxQ := by
            rw [Nat.mod_eq_of_lt hq164, show (256 : BitVec 64).toNat = 256 from rfl] at hq1Le
            unfold vkstMaxQ; omega
          have hcn1 : 1 ≤ inp.cNum := by
            have : inp.cNum ≠ 0 := fun hz => hcnNe (by rw [hz]; rfl); omega
          have hcn2 : inp.cNum ≤ vkstMaxCScale := by
            rw [Nat.mod_eq_of_lt hcn64, show (1024 : BitVec 64).toNat = 1024 from rfl] at hcnLe
            unfold vkstMaxCScale; omega
          have hcd1 : 1 ≤ inp.cDen := by
            have : inp.cDen ≠ 0 := fun hz => hcdNe (by rw [hz]; rfl); omega
          have hcd2 : inp.cDen ≤ vkstMaxCScale := by
            rw [Nat.mod_eq_of_lt hcd64, show (1024 : BitVec 64).toNat = 1024 from rfl] at hc
            unfold vkstMaxCScale; omega
          sym =>
            fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lx0)
            fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo ly0)
            fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lz0)
            fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo (by simpa [hOff] using lx1))
            fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo (by simpa [hOff] using ly1))
            fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo (by simpa [hOff] using lz1))
            fsteps_nogrp
            · ftactic => exact hFail3.val fun h =>
                (vkst_scaled_shift_iff hx0R hq02).mp hc h.2.2.2.2.2.2.2.2.1
            · ftactic => exact hFail3.val fun h =>
                (vkst_scaled_shift_iff hy0R hq02).mp hc h.2.2.2.2.2.2.2.2.2.1
            · ftactic => exact hFail3.val fun h =>
                (vkst_scaled_shift_iff hz0R hq02).mp hc h.2.2.2.2.2.2.2.2.2.2.1
            · ftactic => exact hFail3.val fun h =>
                (vkst_scaled_shift_iff hx1R hq12).mp hc h.2.2.2.2.2.2.2.2.2.2.2.1
            · ftactic => exact hFail3.val fun h =>
                (vkst_scaled_shift_iff hy1R hq12).mp hc h.2.2.2.2.2.2.2.2.2.2.2.2.1
            · ftactic => exact hFail3.val fun h =>
                (vkst_scaled_shift_iff hz1R hq12).mp hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · ftactic =>
                rename_i hx0O hy0O hz0O hx1O hy1O
                have hx0B : vkstInScaledQ inp.p0.q inp.p0.xQ :=
                  Classical.byContradiction (mt (vkst_scaled_shift_iff hx0R hq02).mpr hx0O)
                have hy0B : vkstInScaledQ inp.p0.q inp.p0.yQ :=
                  Classical.byContradiction (mt (vkst_scaled_shift_iff hy0R hq02).mpr hy0O)
                have hz0B : vkstInScaledQ inp.p0.q inp.p0.zQ :=
                  Classical.byContradiction (mt (vkst_scaled_shift_iff hz0R hq02).mpr hz0O)
                have hx1B : vkstInScaledQ inp.p1.q inp.p1.xQ :=
                  Classical.byContradiction (mt (vkst_scaled_shift_iff hx1R hq12).mpr hx1O)
                have hy1B : vkstInScaledQ inp.p1.q inp.p1.yQ :=
                  Classical.byContradiction (mt (vkst_scaled_shift_iff hy1R hq12).mpr hy1O)
                have hz1B : vkstInScaledQ inp.p1.q inp.p1.zQ :=
                  Classical.byContradiction (mt (vkst_scaled_shift_iff hz1R hq12).mpr hc)
                sym =>
                  fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lt0x)
                  fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lt0y)
                  fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lt0z)
                  fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lt1x)
                  fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lt1y)
                  fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lt1z)
                  fsteps_nogrp
                  · ftactic =>
                      exact hFail3.val fun h =>
                        vkst_bv64_shift_fail ht0xR (B := 268435456) (by decide) hc
                          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  · ftactic =>
                      exact hFail3.val fun h =>
                        vkst_bv64_shift_fail ht0yR (B := 268435456) (by decide) hc
                          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  · ftactic =>
                      exact hFail3.val fun h =>
                        vkst_bv64_shift_fail ht0zR (B := 268435456) (by decide) hc
                          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  · ftactic =>
                      exact hFail3.val fun h =>
                        vkst_bv64_shift_fail ht1xR (B := 268435456) (by decide) hc
                          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  · ftactic =>
                      exact hFail3.val fun h =>
                        vkst_bv64_shift_fail ht1yR (B := 268435456) (by decide) hc
                          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  · ftactic =>
                      exact hFail3.val fun h =>
                        vkst_bv64_shift_fail ht1zR (B := 268435456) (by decide) hc
                          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  · ftactic =>
                      rename_i ht0xO ht0yO ht0zO ht1xO ht1yO
                      have ht0xB : vkstInGrad inp.t0x :=
                        vkst_bv64_shift_ok ht0xR (B := 268435456) (by decide) ht0xO
                      have ht0yB : vkstInGrad inp.t0y :=
                        vkst_bv64_shift_ok ht0yR (B := 268435456) (by decide) ht0yO
                      have ht0zB : vkstInGrad inp.t0z :=
                        vkst_bv64_shift_ok ht0zR (B := 268435456) (by decide) ht0zO
                      have ht1xB : vkstInGrad inp.t1x :=
                        vkst_bv64_shift_ok ht1xR (B := 268435456) (by decide) ht1xO
                      have ht1yB : vkstInGrad inp.t1y :=
                        vkst_bv64_shift_ok ht1yR (B := 268435456) (by decide) ht1yO
                      have ht1zB : vkstInGrad inp.t1z :=
                        vkst_bv64_shift_ok ht1zR (B := 268435456) (by decide) hc
                      apply vkst_wp_zero3_ret ht0xR ht0yR ht0zR
                        (fun h0 => hFail3.val fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          h0)
                      intro ht0Nz
                      apply vkst_wp_zero3_ret ht1xR ht1yR ht1zR
                        (fun h1 => hFail3.val fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                          h1)
                      intro ht1Nz
                      have hInV : VkstHermiteInValid inp :=
                        ⟨hq01, hq02, hq11, hq12, hcn1, hcn2, hcd1, hcd2,
                          hx0B, hy0B, hz0B, hx1B, hy1B, hz1B,
                          ht0xB, ht0yB, ht0zB, ht1xB, ht1yB, ht1zB, ht0Nz, ht1Nz⟩
                      have hQOk := hHold.val.elim (fun h => h.2) (fun h => absurd hInV h.1)
                      have hQOkH : VkstHold (∀ m',
                          (VkstBezierOutAt pOut (vkstFitHermiteBezier inp) ⋆ R) m' →
                          Q (1#64, ()) m') := ⟨hQOk⟩
                      clear hHold hFail3 hQOk
                      have hBnds := vkst_bezier_in64_bounds inp hInV
                      have hWDef : 3 * inp.p0.q * inp.p1.q * inp.cDen =
                        (vkstFitHermiteBezier inp).wDen := rfl
                      have hB0xE : ((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.xQ =
                        (vkstFitHermiteBezier inp).b0x := rfl
                      have hB0yE : ((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.yQ =
                        (vkstFitHermiteBezier inp).b0y := rfl
                      have hB0zE : ((3 * inp.p1.q * inp.cDen : Nat) : Int) * inp.p0.zQ =
                        (vkstFitHermiteBezier inp).b0z := rfl
                      have hB1xE : (vkstFitHermiteBezier inp).b0x +
                        ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t0x =
                        (vkstFitHermiteBezier inp).b1x := rfl
                      have hB1yE : (vkstFitHermiteBezier inp).b0y +
                        ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t0y =
                        (vkstFitHermiteBezier inp).b1y := rfl
                      have hB1zE : (vkstFitHermiteBezier inp).b0z +
                        ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t0z =
                        (vkstFitHermiteBezier inp).b1z := rfl
                      have hB3xE : ((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.xQ =
                        (vkstFitHermiteBezier inp).b3x := rfl
                      have hB3yE : ((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.yQ =
                        (vkstFitHermiteBezier inp).b3y := rfl
                      have hB3zE : ((3 * inp.p0.q * inp.cDen : Nat) : Int) * inp.p1.zQ =
                        (vkstFitHermiteBezier inp).b3z := rfl
                      have hB2xE : (vkstFitHermiteBezier inp).b3x -
                        ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t1x =
                        (vkstFitHermiteBezier inp).b2x := rfl
                      have hB2yE : (vkstFitHermiteBezier inp).b3y -
                        ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t1y =
                        (vkstFitHermiteBezier inp).b2y := rfl
                      have hB2zE : (vkstFitHermiteBezier inp).b3z -
                        ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) * inp.t1z =
                        (vkstFitHermiteBezier inp).b2z := rfl
                      have hMnXE : vkstFloorDivU64 (min (min (min (vkstFitHermiteBezier inp).b0x
                        (vkstFitHermiteBezier inp).b1x) (vkstFitHermiteBezier inp).b2x)
                        (vkstFitHermiteBezier inp).b3x) (vkstFitHermiteBezier inp).wDen =
                        (vkstFitHermiteBezier inp).minX := rfl
                      have hMnYE : vkstFloorDivU64 (min (min (min (vkstFitHermiteBezier inp).b0y
                        (vkstFitHermiteBezier inp).b1y) (vkstFitHermiteBezier inp).b2y)
                        (vkstFitHermiteBezier inp).b3y) (vkstFitHermiteBezier inp).wDen =
                        (vkstFitHermiteBezier inp).minY := rfl
                      have hMnZE : vkstFloorDivU64 (min (min (min (vkstFitHermiteBezier inp).b0z
                        (vkstFitHermiteBezier inp).b1z) (vkstFitHermiteBezier inp).b2z)
                        (vkstFitHermiteBezier inp).b3z) (vkstFitHermiteBezier inp).wDen =
                        (vkstFitHermiteBezier inp).minZ := rfl
                      have hMxXE : -vkstFloorDivU64 (-(max (max (max (vkstFitHermiteBezier inp).b0x
                        (vkstFitHermiteBezier inp).b1x) (vkstFitHermiteBezier inp).b2x)
                        (vkstFitHermiteBezier inp).b3x)) (vkstFitHermiteBezier inp).wDen =
                        (vkstFitHermiteBezier inp).maxX := rfl
                      have hMxYE : -vkstFloorDivU64 (-(max (max (max (vkstFitHermiteBezier inp).b0y
                        (vkstFitHermiteBezier inp).b1y) (vkstFitHermiteBezier inp).b2y)
                        (vkstFitHermiteBezier inp).b3y)) (vkstFitHermiteBezier inp).wDen =
                        (vkstFitHermiteBezier inp).maxY := rfl
                      have hMxZE : -vkstFloorDivU64 (-(max (max (max (vkstFitHermiteBezier inp).b0z
                        (vkstFitHermiteBezier inp).b1z) (vkstFitHermiteBezier inp).b2z)
                        (vkstFitHermiteBezier inp).b3z)) (vkstFitHermiteBezier inp).wDen =
                        (vkstFitHermiteBezier inp).maxZ := rfl
                      have hPadE : (vkstFitHermiteBezier inp).pad = 0 := rfl
                      generalize vkstFitHermiteBezier inp = b at *
                      obtain ⟨hwPos, hwLt, hb0xB, hb0yB, hb0zB, hb1xB, hb1yB, hb1zB,
                        hb2xB, hb2yB, hb2zB, hb3xB, hb3yB, hb3zB, hmnxB, hmxxB, hmnyB, hmxyB,
                        hmnzB, hmxzB, hminX64, hminY64, hminZ64, hmaxX64, hmaxY64, hmaxZ64⟩ := hBnds
                      have hQOkH' := hQOkH; clear hQOkH
                      have hIn64 : ∀ {v : Int}, -(2 ^ 58 : Int) ≤ v ∧ v ≤ 2 ^ 58 →
                          vkstInI64 v := fun h => ⟨by omega, by omega⟩
                      have ⟨hwBv, hk0Bv, hk1Bv, hktBv⟩ :=
                        vkst_fit_coeffs_bv (q0 := inp.p0.q) (q1 := inp.p1.q)
                          (cn := inp.cNum) (cd := inp.cDen) hq02 hq12 hcn2 hcd2
                      rw [hWDef] at hwBv
                      repeat (first
                        | with_reducible apply vkst_sf_add64_vv
                        | with_reducible apply vkst_sf_sub64_vv
                        | with_reducible apply vkst_sf_mul64_vv
                        | with_reducible apply vkst_sf_mul64_iv)
                      rw [hwBv, hk0Bv, hk1Bv, hktBv]
                      simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add, vkst_bv64_ofInt_sub_eq]
                      rw [hB0xE, hB0yE, hB0zE, hB3xE, hB3yE, hB3zE]
                      rw [hB1xE, hB1yE, hB1zE, hB2xE, hB2yE, hB2zE]
                      have hMinB : ∀ {u v : Int}, -(2 ^ 58 : Int) ≤ u ∧ u ≤ 2 ^ 58 →
                          -(2 ^ 58 : Int) ≤ v ∧ v ≤ 2 ^ 58 →
                          -(2 ^ 58 : Int) ≤ min u v ∧ min u v ≤ 2 ^ 58 := fun hu hv =>
                            ⟨by omega, by omega⟩
                      have hMaxB : ∀ {u v : Int}, -(2 ^ 58 : Int) ≤ u ∧ u ≤ 2 ^ 58 →
                          -(2 ^ 58 : Int) ≤ v ∧ v ≤ 2 ^ 58 →
                          -(2 ^ 58 : Int) ≤ max u v ∧ max u v ≤ 2 ^ 58 := fun hu hv =>
                            ⟨by omega, by omega⟩
                      apply vkst_wp_min_i64 (hIn64 hb0xB) (hIn64 hb1xB)
                      apply vkst_wp_max_i64 (hIn64 hb0xB) (hIn64 hb1xB)
                      apply vkst_wp_min_i64 (hIn64 (hMinB hb0xB hb1xB)) (hIn64 hb2xB)
                      apply vkst_wp_max_i64 (hIn64 (hMaxB hb0xB hb1xB)) (hIn64 hb2xB)
                      apply vkst_wp_min_i64 (hIn64 (hMinB (hMinB hb0xB hb1xB) hb2xB)) (hIn64 hb3xB)
                      apply vkst_wp_max_i64 (hIn64 (hMaxB (hMaxB hb0xB hb1xB) hb2xB)) (hIn64 hb3xB)
                      apply vkst_wp_min_i64 (hIn64 hb0yB) (hIn64 hb1yB)
                      apply vkst_wp_max_i64 (hIn64 hb0yB) (hIn64 hb1yB)
                      apply vkst_wp_min_i64 (hIn64 (hMinB hb0yB hb1yB)) (hIn64 hb2yB)
                      apply vkst_wp_max_i64 (hIn64 (hMaxB hb0yB hb1yB)) (hIn64 hb2yB)
                      apply vkst_wp_min_i64 (hIn64 (hMinB (hMinB hb0yB hb1yB) hb2yB)) (hIn64 hb3yB)
                      apply vkst_wp_max_i64 (hIn64 (hMaxB (hMaxB hb0yB hb1yB) hb2yB)) (hIn64 hb3yB)
                      apply vkst_wp_min_i64 (hIn64 hb0zB) (hIn64 hb1zB)
                      apply vkst_wp_max_i64 (hIn64 hb0zB) (hIn64 hb1zB)
                      apply vkst_wp_min_i64 (hIn64 (hMinB hb0zB hb1zB)) (hIn64 hb2zB)
                      apply vkst_wp_max_i64 (hIn64 (hMaxB hb0zB hb1zB)) (hIn64 hb2zB)
                      apply vkst_wp_min_i64 (hIn64 (hMinB (hMinB hb0zB hb1zB) hb2zB)) (hIn64 hb3zB)
                      apply vkst_wp_max_i64 (hIn64 (hMaxB (hMaxB hb0zB hb1zB) hb2zB)) (hIn64 hb3zB)
                      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12,
                        ok13, ok14, ok15, ok16, ok17, ok18, ok19, hFin⟩ :=
                        vkst_bezier_store20 hSlotsR
                          (hIn64 hb0xB) (hIn64 hb0yB) (hIn64 hb0zB)
                          (hIn64 hb1xB) (hIn64 hb1yB) (hIn64 hb1zB)
                          (hIn64 hb2xB) (hIn64 hb2yB) (hIn64 hb2zB)
                          (hIn64 hb3xB) (hIn64 hb3yB) (hIn64 hb3zB)
                          (by omega) hminX64 hminY64 hminZ64 hmaxX64 hmaxY64 hmaxZ64 hPadE
                      have hNegB : ∀ {u : Int}, -(2 ^ 58 : Int) ≤ u ∧ u ≤ 2 ^ 58 →
                          -(2 ^ 58 : Int) ≤ -u ∧ -u ≤ 2 ^ 58 := fun hu => ⟨by omega, by omega⟩
                      apply vkst_sf_store64_p ok0
                      apply vkst_sf_store64_off ok1
                      apply vkst_sf_store64_off ok2
                      apply vkst_sf_store64_off ok3
                      apply vkst_sf_store64_off ok4
                      apply vkst_sf_store64_off ok5
                      apply vkst_sf_store64_off ok6
                      apply vkst_sf_store64_off ok7
                      apply vkst_sf_store64_off ok8
                      apply vkst_sf_store64_off ok9
                      apply vkst_sf_store64_off ok10
                      apply vkst_sf_store64_off ok11
                      apply vkst_sf_store64_off ok12
                      apply vkst_sf_fdiv_call hFdiv hmnxB hwPos hwLt; rw [hMnXE]
                      apply vkst_sf_store64_off ok13
                      apply vkst_sf_fdiv_call hFdiv hmnyB hwPos hwLt; rw [hMnYE]
                      apply vkst_sf_store64_off ok14
                      apply vkst_sf_fdiv_call hFdiv hmnzB hwPos hwLt; rw [hMnZE]
                      apply vkst_sf_store64_off ok15
                      apply vkst_sf_sub0_iv
                      apply vkst_sf_fdiv_call hFdiv (hNegB hmxxB) hwPos hwLt
                      apply vkst_sf_sub0_iv; rw [hMxXE]
                      apply vkst_sf_store64_off ok16
                      apply vkst_sf_sub0_iv
                      apply vkst_sf_fdiv_call hFdiv (hNegB hmxyB) hwPos hwLt
                      apply vkst_sf_sub0_iv; rw [hMxYE]
                      apply vkst_sf_store64_off ok17
                      apply vkst_sf_sub0_iv
                      apply vkst_sf_fdiv_call hFdiv (hNegB hmxzB) hwPos hwLt
                      apply vkst_sf_sub0_iv; rw [hMxZE]
                      apply vkst_sf_store64_off ok18
                      apply vkst_sf_store64_imm_off ok19
                      exact hQOkH'.val _ hFin

#assert_std3 vkst_fit_hermite_bezier_seg_wp

/-! ## 3. Function `18`: `brep_vkst_detect_branch_and_split` WP Proof -/

private theorem vkst_plane_eval_bv (pl : VkstPlaneModel) (pt : VkstRatPt3Model)
    (hPl : VkstPlaneValid pl) (hPt : 1 ≤ pt.q ∧ pt.q ≤ vkstMaxQ ∧
      vkstInScaledQ pt.q pt.xQ ∧ vkstInScaledQ pt.q pt.yQ ∧ vkstInScaledQ pt.q pt.zQ) :
    BitVec.ofInt 64 pl.ax * BitVec.ofInt 64 pt.xQ +
    BitVec.ofInt 64 pl.ay * BitVec.ofInt 64 pt.yQ +
    BitVec.ofInt 64 pl.az * BitVec.ofInt 64 pt.zQ +
    BitVec.ofInt 64 pl.d * BitVec.ofNat 64 pt.q =
      BitVec.ofInt 64 (vkstPlaneEvalQ pl pt) ∧
    vkstInI64 (vkstPlaneEvalQ pl pt) := by
  rcases hPl with ⟨hax, hay, haz, hd, _⟩
  rcases hPt with ⟨hq1, hq2, hx, hy, hz⟩
  unfold vkstInPlaneA vkstPlaneABound at hax hay haz
  unfold vkstInPlaneD vkstPlaneDBound at hd
  unfold vkstMaxQ at hq2
  unfold vkstInScaledQ vkstCoordBound at hx hy hz
  have hpx := vkst_int_mul_bound (a := pl.ax) (b := pt.xQ) (A := 1024) (B := 16384 * 256) hax (by
    omega)
  have hpy := vkst_int_mul_bound (a := pl.ay) (b := pt.yQ) (A := 1024) (B := 16384 * 256) hay (by
    omega)
  have hpz := vkst_int_mul_bound (a := pl.az) (b := pt.zQ) (A := 1024) (B := 16384 * 256) haz (by
    omega)
  have hpd := vkst_int_mul_bound (a := pl.d) (b := (pt.q : Int)) (A := 268435456) (B := 256) hd (by
    omega)
  have hqCast : BitVec.ofNat 64 pt.q = BitVec.ofInt 64 (pt.q : Int) := rfl
  constructor
  · rw [hqCast]; simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add]; rfl
  · unfold vkstPlaneEvalQ; constructor <;> omega

private theorem vkst_findCrossPlane_drop_step (planes : List VkstPlaneModel)
    (p0 p1 : VkstRatPt3Model) (j : Nat) (hj : j < planes.length) :
    vkstFindCrossPlane.go p0 p1 j (planes.drop j) =
      if vkstPlaneCrossesB (planes[j]'hj) p0 p1 then some j
      else vkstFindCrossPlane.go p0 p1 (j + 1) (planes.drop (j + 1)) := by
  have hd : planes.drop j = (planes[j]'hj) :: planes.drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hj]
  rw [hd]; rfl

private theorem vkst_findCrossPlane_drop_end (planes : List VkstPlaneModel)
    (p0 p1 : VkstRatPt3Model) :
    vkstFindCrossPlane.go p0 p1 planes.length (planes.drop planes.length) = none := by
  rw [List.drop_length]; rfl

private theorem vkst_splitEvt_store_one (base : BitVec 64) (acc : List VkstSplitEvtModel)
    (outCap : Nat) (e : VkstSplitEvtModel) (R : Mem 64 → Prop) (m : Mem 64)
    (hLt : acc.length < outCap)
    (he0 : e.sampleIdx < 2 ^ 64) (he1 : e.kind < 2 ^ 64)
    (he2 : e.planeIdx < 2 ^ 64) (he3 : e.pad < 2 ^ 64)
    (hm : (VkstSplitEvtArrayAt base acc ⋆
      VkstSplitEvtSlots (base + BitVec.ofNat 64 (32 * acc.length)) (outCap - acc.length) ⋆ R) m) :
    let pE := base + BitVec.ofNat 64 (32 * acc.length)
    let m1 := storeMem m i64 pE (BitVec.ofNat 64 e.sampleIdx)
    let m2 := storeMem m1 i64 (pE + 8#64) (BitVec.ofNat 64 e.kind)
    let m3 := storeMem m2 i64 (pE + 16#64) (BitVec.ofNat 64 e.planeIdx)
    let m4 := storeMem m3 i64 (pE + 24#64) (BitVec.ofNat 64 e.pad)
    storeOk m i64 pE ∧
    storeOk m1 i64 (pE + 8#64) ∧
    storeOk m2 i64 (pE + 16#64) ∧
    storeOk m3 i64 (pE + 24#64) ∧
    (VkstSplitEvtArrayAt base (acc ++ [e]) ⋆
      VkstSplitEvtSlots (base + BitVec.ofNat 64 (32 * (acc ++ [e]).length))
        (outCap - (acc ++ [e]).length) ⋆ R) m4 := by
  have hSub : outCap - acc.length = (outCap - (acc.length + 1)) + 1 := by omega
  have hPeel : VkstSplitEvtSlots (base + BitVec.ofNat 64 (32 * acc.length)) (outCap - acc.length) =
      (VkstWord64Slots (base + BitVec.ofNat 64 (32 * acc.length)) 4 ⋆
       VkstSplitEvtSlots (base + BitVec.ofNat 64 (32 * acc.length) + 32#64)
         (outCap - (acc.length + 1))) := by
    rw [hSub]; rfl
  rw [hPeel] at hm
  let pE := base + BitVec.ofNat 64 (32 * acc.length)
  have h4 : VkstWord64Slots pE 4 =
      (VkstWord64Slots pE 1 ⋆ VkstWord64Slots (pE + 8#64) 1 ⋆
       VkstWord64Slots (pE + 16#64) 1 ⋆ VkstWord64Slots (pE + 24#64) 1) := by
    have a1 := vkst_word64Slots_append pE 1 3
    have a2 := vkst_word64Slots_append (pE + 8#64) 1 2
    have a3 := vkst_word64Slots_append (pE + 16#64) 1 1
    simp only [BitVec.add_assoc] at a2 a3
    change VkstWord64Slots (pE + 8#64) 3 = (VkstWord64Slots (pE + 8#64) 1 ⋆ VkstWord64Slots (pE +
      16#64) 2) at a2
    change VkstWord64Slots (pE + 16#64) 2 = (VkstWord64Slots (pE + 16#64) 1 ⋆ VkstWord64Slots (pE +
      24#64) 1) at a3
    rw [a1, a2, a3]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [h4] at hm
  obtain ⟨ok0, h1⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 e.sampleIdx) (fperm% hm :
    (VkstWord64Slots pE 1 ⋆ _) _)
  obtain ⟨ok1, h2⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 e.kind) (fperm% h1 :
    (VkstWord64Slots (pE + 8#64) 1 ⋆ _) _)
  obtain ⟨ok2, h3⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 e.planeIdx) (fperm% h2 :
    (VkstWord64Slots (pE + 16#64) 1 ⋆ _) _)
  obtain ⟨ok3, h4'⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 e.pad) (fperm% h3 :
    (VkstWord64Slots (pE + 24#64) 1 ⋆ _) _)
  refine ⟨ok0, ok1, ok2, ok3, ?_⟩
  rw [vkst_splitEvtArrayAt_append_one]
  have hLen : (acc ++ [e]).length = acc.length + 1 := by simp
  rw [hLen]
  have hPtr : pE + 32#64 = base + BitVec.ofNat 64 (32 * (acc.length + 1)) := by
    dsimp only [pE]; rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hPtr] at h4'
  obtain ⟨ma, mb, hu, hdj, hC, hRest⟩ := sep_iff.mp
    (fperm% h4' : ((cell64 pE _ ⋆ cell64 (pE + 8#64) _ ⋆
      cell64 (pE + 16#64) _ ⋆ cell64 (pE + 24#64) _) ⋆
      (VkstSplitEvtArrayAt base acc ⋆
       VkstSplitEvtSlots (base + BitVec.ofNat 64 (32 * (acc.length + 1)))
         (outCap - (acc.length + 1)) ⋆ R)) _)
  have hEvt : VkstSplitEvtAt pE e ma := ⟨he0, he1, he2, he3, hC⟩
  have hAll := sep_iff.mpr ⟨ma, mb, hu, hdj, hEvt, hRest⟩
  fperm hAll

private theorem vkst_split_recover_slots (base : BitVec 64) (acc : List VkstSplitEvtModel)
    (outCap : Nat) (R : Mem 64 → Prop) (m : Mem 64) (hLe : acc.length ≤ outCap)
    (hm : (VkstSplitEvtArrayAt base acc ⋆
      VkstSplitEvtSlots (base + BitVec.ofNat 64 (32 * acc.length)) (outCap - acc.length) ⋆ R) m) :
    (VkstSplitEvtSlots base outCap ⋆ R) m := by
  have h1 := vkst_splitEvtSlots_of_arrayAt base acc (fperm% hm : (VkstSplitEvtArrayAt base acc ⋆
    _) m)
  have h2 := vkst_splitEvtSlots_append base acc.length (outCap - acc.length)
  rw [show acc.length + (outCap - acc.length) = outCap by omega] at h2
  have h3 : ((VkstSplitEvtSlots base acc.length ⋆
      VkstSplitEvtSlots (base + BitVec.ofNat 64 (32 * acc.length))
        (outCap - acc.length)) ⋆ R) m := by fperm h1
  rw [← h2] at h3; exact h3

private theorem vkst_split_idx_ptr {base : BitVec 64} {k : BitVec 64} (_hk : True := trivial) :
    base + k * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * k.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat, Nat.mul_comm]

private abbrev vkstDetectSplitLoop3Expr
    (pSa pSb pSplits pInfo ptsPtr plPtr nPtsBv nPlBv capBv jInit : BitVec 64) :
    Expr Val Cont [i64] :=
    .group (sig := [[i64, i64, i64]]) (fun Js => Blocks.cons (fun p_23 => .let_ (Op.mk
    (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p_23.snd.fst, Arg.var nPtsBv, ())) fun
    p_24 => .jnz (Arg.var p_24.fst) (.let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.snd.fst,
    Arg.imm 32, ())) fun p_25 => .let_ (Op.mk (OpCode.add i64) (Arg.var ptsPtr, Arg.var
    p_25.fst, ())) fun p_26 => .let_ (Op.mk (OpCode.add i64) (Arg.var pInfo, Arg.imm 16, ()))
    fun p_27 => .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkst_ssi_tangent_q"
    (Arg.var pSa, Arg.var pSb, Arg.var p_26.fst, Arg.var p_27.fst, ()) fun p_28 => .let_
    (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p_28.fst, Arg.imm 1, ())) fun p_29
    => .jnz (Arg.var p_29.fst) (.ret (Arg.var p_28.fst, ())) (.group (sig := [[i64, i64]])
    (fun _Js_1 => Blocks.cons (fun qp_1 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_23.snd.fst,
    Arg.imm 1, ())) fun p_30 => .jump Js.fst (Arg.var qp_1.fst, Arg.var p_30.fst, Arg.var
    qp_1.snd.fst, ())) Blocks.nil) fun Js => .let_ (Op.mk (OpCode.add i64) (Arg.var pInfo,
    Arg.imm 104, ())) fun p_30 => .load i64 (Arg.var p_30.fst) fun ld_5 => .let_ (Op.mk
    (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ld_5, Arg.imm 2, ())) fun p_31 => .jnz
    (Arg.var p_31.fst) (.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool rfl) (Arg.var
    p_23.snd.snd.fst, Arg.var capBv, ())) fun p_32 => .jnz (Arg.var p_32.fst) (.ret (Arg.imm
    5, ())) (.let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.snd.snd.fst, Arg.imm 32, ())) fun
    p_33 => .let_ (Op.mk (OpCode.add i64) (Arg.var pSplits, Arg.var p_33.fst, ())) fun p_34 =>
    .store (t := i64) (Arg.var p_23.snd.fst) (Arg.var p_34.fst) (.let_ (Op.mk (OpCode.mul i64)
    (Arg.var p_23.snd.snd.fst, Arg.imm 32, ())) fun p_35 => .let_ (Op.mk (OpCode.add i64)
    (Arg.var pSplits, Arg.var p_35.fst, ())) fun p_36 => .let_ (Op.mk (OpCode.add i64)
    (Arg.var p_36.fst, Arg.imm 8, ())) fun p_37 => .store (t := i64) (Arg.imm 2) (Arg.var
    p_37.fst) (.let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.snd.snd.fst, Arg.imm 32, ())) fun
    p_38 => .let_ (Op.mk (OpCode.add i64) (Arg.var pSplits, Arg.var p_38.fst, ())) fun p_39 =>
    .let_ (Op.mk (OpCode.add i64) (Arg.var p_39.fst, Arg.imm 16, ())) fun p_40 => .store (t :=
    i64) (Arg.imm 0) (Arg.var p_40.fst) (.let_ (Op.mk (OpCode.mul i64) (Arg.var
    p_23.snd.snd.fst, Arg.imm 32, ())) fun p_41 => .let_ (Op.mk (OpCode.add i64) (Arg.var
    pSplits, Arg.var p_41.fst, ())) fun qp_2 => .let_ (Op.mk (OpCode.add i64) (Arg.var
    qp_2.fst, Arg.imm 24, ())) fun qp_3 => .store (t := i64) (Arg.imm 0) (Arg.var qp_3.fst)
    (.let_ (Op.mk (OpCode.add i64) (Arg.var p_23.snd.snd.fst, Arg.imm 1, ())) fun qp_4 =>
    .jump Js.fst (Arg.var p_23.fst, Arg.var qp_4.fst, ()))))))) (.group (sig := [[i64, i64]])
    (fun _Js_1 => Blocks.cons (fun qp_5 => .jump Js.fst (Arg.var qp_5.fst, Arg.var
    qp_5.snd.fst, ())) Blocks.nil) fun Js => .let_ (Op.mk (OpCode.add i64) (Arg.var
    p_23.snd.fst, Arg.imm 1, ())) fun p_32 => .let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool
    rfl) (Arg.var p_32.fst, Arg.var nPtsBv, ())) fun p_33 => .jnz (Arg.var p_33.fst) (.let_
    (Op.mk (OpCode.mul i64) (Arg.var p_23.snd.fst, Arg.imm 32, ())) fun p_34 => .let_ (Op.mk
    (OpCode.add i64) (Arg.var ptsPtr, Arg.var p_34.fst, ())) fun p_35 => .load i64 (Arg.var
    p_35.fst) fun ldX_1 => .let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.snd.fst, Arg.imm 32,
    ())) fun p_36 => .let_ (Op.mk (OpCode.add i64) (Arg.var ptsPtr, Arg.var p_36.fst, ())) fun
    p_37 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_37.fst, Arg.imm 8, ())) fun p_38 => .load
    i64 (Arg.var p_38.fst) fun ld_6 => .let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.snd.fst,
    Arg.imm 32, ())) fun p_39 => .let_ (Op.mk (OpCode.add i64) (Arg.var ptsPtr, Arg.var
    p_39.fst, ())) fun p_40 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_40.fst, Arg.imm 16,
    ())) fun p_41 => .load i64 (Arg.var p_41.fst) fun ld_7 => .let_ (Op.mk (OpCode.mul i64)
    (Arg.var p_23.snd.fst, Arg.imm 32, ())) fun p_42 => .let_ (Op.mk (OpCode.add i64) (Arg.var
    ptsPtr, Arg.var p_42.fst, ())) fun p_43 => .let_ (Op.mk (OpCode.add i64) (Arg.var
    p_43.fst, Arg.imm 24, ())) fun p_44 => .load i64 (Arg.var p_44.fst) fun ld_8 => .let_
    (Op.mk (OpCode.add i64) (Arg.var p_23.snd.fst, Arg.imm 1, ())) fun p_45 => .let_ (Op.mk
    (OpCode.mul i64) (Arg.var p_45.fst, Arg.imm 32, ())) fun p_46 => .let_ (Op.mk (OpCode.add
    i64) (Arg.var ptsPtr, Arg.var p_46.fst, ())) fun p_47 => .load i64 (Arg.var p_47.fst) fun
    ld_9 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_23.snd.fst, Arg.imm 1, ())) fun p_48 =>
    .let_ (Op.mk (OpCode.mul i64) (Arg.var p_48.fst, Arg.imm 32, ())) fun p_49 => .let_ (Op.mk
    (OpCode.add i64) (Arg.var ptsPtr, Arg.var p_49.fst, ())) fun p_50 => .let_ (Op.mk
    (OpCode.add i64) (Arg.var p_50.fst, Arg.imm 8, ())) fun p_51 => .load i64 (Arg.var
    p_51.fst) fun ld_10 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_23.snd.fst, Arg.imm 1,
    ())) fun p_52 => .let_ (Op.mk (OpCode.mul i64) (Arg.var p_52.fst, Arg.imm 32, ())) fun
    p_53 => .let_ (Op.mk (OpCode.add i64) (Arg.var ptsPtr, Arg.var p_53.fst, ())) fun p_54 =>
    .let_ (Op.mk (OpCode.add i64) (Arg.var p_54.fst, Arg.imm 16, ())) fun p_55 => .load i64
    (Arg.var p_55.fst) fun ld_11 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_23.snd.fst,
    Arg.imm 1, ())) fun p_56 => .let_ (Op.mk (OpCode.mul i64) (Arg.var p_56.fst, Arg.imm 32,
    ())) fun p_57 => .let_ (Op.mk (OpCode.add i64) (Arg.var ptsPtr, Arg.var p_57.fst, ())) fun
    p_58 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_58.fst, Arg.imm 24, ())) fun p_59 =>
    .load i64 (Arg.var p_59.fst) fun ld_12 => .group (sig := [[i64, i64]]) (fun _Js_1 =>
    Blocks.cons (fun qp_6 => .jump Js.fst (Arg.var qp_6.fst, Arg.var qp_6.snd.fst, ()))
    Blocks.nil) fun Js => .group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p_60 => .let_
    (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p_60.fst, Arg.var nPlBv, ())) fun
    p_61 => .jnz (Arg.var p_61.fst) (.let_ (Op.mk (OpCode.mul i64) (Arg.var p_60.fst, Arg.imm
    32, ())) fun p_62 => .let_ (Op.mk (OpCode.add i64) (Arg.var plPtr, Arg.var p_62.fst, ()))
    fun p_63 => .load i64 (Arg.var p_63.fst) fun ld_13 => .let_ (Op.mk (OpCode.mul i64)
    (Arg.var p_60.fst, Arg.imm 32, ())) fun p_64 => .let_ (Op.mk (OpCode.add i64) (Arg.var
    plPtr, Arg.var p_64.fst, ())) fun p_65 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_65.fst,
    Arg.imm 8, ())) fun p_66 => .load i64 (Arg.var p_66.fst) fun ld_14 => .let_ (Op.mk
    (OpCode.mul i64) (Arg.var p_60.fst, Arg.imm 32, ())) fun p_67 => .let_ (Op.mk (OpCode.add
    i64) (Arg.var plPtr, Arg.var p_67.fst, ())) fun p_68 => .let_ (Op.mk (OpCode.add i64)
    (Arg.var p_68.fst, Arg.imm 16, ())) fun p_69 => .load i64 (Arg.var p_69.fst) fun ld_15 =>
    .let_ (Op.mk (OpCode.mul i64) (Arg.var p_60.fst, Arg.imm 32, ())) fun p_70 => .let_ (Op.mk
    (OpCode.add i64) (Arg.var plPtr, Arg.var p_70.fst, ())) fun p_71 => .let_ (Op.mk
    (OpCode.add i64) (Arg.var p_71.fst, Arg.imm 24, ())) fun p_72 => .load i64 (Arg.var
    p_72.fst) fun ld_16 => .let_ (Op.mk (OpCode.mul i64) (Arg.var ld_13, Arg.var ldX_1, ()))
    fun p_73 => .let_ (Op.mk (OpCode.mul i64) (Arg.var ld_14, Arg.var ld_6, ())) fun p_74 =>
    .let_ (Op.mk (OpCode.add i64) (Arg.var p_73.fst, Arg.var p_74.fst, ())) fun p_75 => .let_
    (Op.mk (OpCode.mul i64) (Arg.var ld_15, Arg.var ld_7, ())) fun p_76 => .let_ (Op.mk
    (OpCode.add i64) (Arg.var p_75.fst, Arg.var p_76.fst, ())) fun p_77 => .let_ (Op.mk
    (OpCode.mul i64) (Arg.var ld_16, Arg.var ld_8, ())) fun p_78 => .let_ (Op.mk (OpCode.add
    i64) (Arg.var p_77.fst, Arg.var p_78.fst, ())) fun p_79 => .let_ (Op.mk (OpCode.mul i64)
    (Arg.var ld_13, Arg.var ld_9, ())) fun p_80 => .let_ (Op.mk (OpCode.mul i64) (Arg.var
    ld_14, Arg.var ld_10, ())) fun p_81 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_80.fst,
    Arg.var p_81.fst, ())) fun p_82 => .let_ (Op.mk (OpCode.mul i64) (Arg.var ld_15, Arg.var
    ld_11, ())) fun p_83 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_82.fst, Arg.var p_83.fst,
    ())) fun p_84 => .let_ (Op.mk (OpCode.mul i64) (Arg.var ld_16, Arg.var ld_12, ())) fun
    p_85 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_84.fst, Arg.var p_85.fst, ())) fun p_86
    => .group (sig := [[]]) (fun _Js_2 => Blocks.cons (fun _p_87 => .let_ (Op.mk (OpCode.cmp
    CmpOp.uge i64 Ty.bool rfl) (Arg.var p_23.snd.snd.fst, Arg.var capBv, ())) fun p_88 => .jnz
    (Arg.var p_88.fst) (.ret (Arg.imm 5, ())) (.let_ (Op.mk (OpCode.mul i64) (Arg.var
    p_23.snd.snd.fst, Arg.imm 32, ())) fun p_89 => .let_ (Op.mk (OpCode.add i64) (Arg.var
    pSplits, Arg.var p_89.fst, ())) fun p_90 => .store (t := i64) (Arg.var p_23.snd.fst)
    (Arg.var p_90.fst) (.let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.snd.snd.fst, Arg.imm 32,
    ())) fun p_91 => .let_ (Op.mk (OpCode.add i64) (Arg.var pSplits, Arg.var p_91.fst, ()))
    fun p_92 => .let_ (Op.mk (OpCode.add i64) (Arg.var p_92.fst, Arg.imm 8, ())) fun p_93 =>
    .store (t := i64) (Arg.imm 1) (Arg.var p_93.fst) (.let_ (Op.mk (OpCode.mul i64) (Arg.var
    p_23.snd.snd.fst, Arg.imm 32, ())) fun p_94 => .let_ (Op.mk (OpCode.add i64) (Arg.var
    pSplits, Arg.var p_94.fst, ())) fun p_95 => .let_ (Op.mk (OpCode.add i64) (Arg.var
    p_95.fst, Arg.imm 16, ())) fun p_96 => .store (t := i64) (Arg.var p_60.fst) (Arg.var
    p_96.fst) (.let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.snd.snd.fst, Arg.imm 32, ())) fun
    p_97 => .let_ (Op.mk (OpCode.add i64) (Arg.var pSplits, Arg.var p_97.fst, ())) fun qp_7 =>
    .let_ (Op.mk (OpCode.add i64) (Arg.var qp_7.fst, Arg.imm 24, ())) fun qp_8 => .store (t :=
    i64) (Arg.imm 0) (Arg.var qp_8.fst) (.let_ (Op.mk (OpCode.add i64) (Arg.var
    p_23.snd.snd.fst, Arg.imm 1, ())) fun qp_9 => .jump Js.fst (Arg.var p_60.fst, Arg.var
    qp_9.fst, ()))))))) Blocks.nil) fun Js => .let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool
    rfl) (Arg.var p_79.fst, Arg.imm 0, ())) fun qp_10 => .jnz (Arg.var qp_10.fst) (.jump
    Js.fst ()) (.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p_86.fst, Arg.imm
    0, ())) fun qp_11 => .jnz (Arg.var qp_11.fst) (.jump Js.fst ()) (.group (sig := [[]]) (fun
    _Js_2 => Blocks.cons (fun _qp_12 => .group (sig := [[]]) (fun _Js => Blocks.cons (fun _qp_13
    => .let_ (Op.mk (OpCode.add i64) (Arg.var p_60.fst, Arg.imm 1, ())) fun qp_14 => .jump
    Js_1.fst (Arg.var qp_14.fst, ())) Blocks.nil) fun Js_3 => .let_ (Op.mk (OpCode.cmp
    CmpOp.sgt i64 Ty.bool rfl) (Arg.var p_79.fst, Arg.imm 0, ())) fun qp_15 => .jnz (Arg.var
    qp_15.fst) (.let_ (Op.mk (OpCode.cmp CmpOp.slt i64 Ty.bool rfl) (Arg.var p_86.fst, Arg.imm
    0, ())) fun qp_16 => .jnz (Arg.var qp_16.fst) (.jump Js.fst ()) (.jump Js_3.fst ()))
    (.jump Js_3.fst ())) Blocks.nil) fun Js_2 => .let_ (Op.mk (OpCode.cmp CmpOp.slt i64
    Ty.bool rfl) (Arg.var p_79.fst, Arg.imm 0, ())) fun qp_17 => .jnz (Arg.var qp_17.fst)
    (.let_ (Op.mk (OpCode.cmp CmpOp.sgt i64 Ty.bool rfl) (Arg.var p_86.fst, Arg.imm 0, ()))
    fun qp_18 => .jnz (Arg.var qp_18.fst) (.jump Js.fst ()) (.jump Js_2.fst ())) (.jump
    Js_2.fst ())))) (.jump Js.fst (Arg.var p_60.fst, Arg.var p_23.snd.snd.fst, ())))
    Blocks.nil) fun Js => .jump Js.fst (Arg.imm 0, ())) (.jump Js.fst (Arg.var p_23.fst,
    Arg.var p_23.snd.snd.fst, ()))))) (.store (t := i64) (Arg.var p_23.snd.snd.fst) (Arg.var
    pInfo) (.let_ (Op.mk (OpCode.add i64) (Arg.var pInfo, Arg.imm 8, ())) fun qp_19 => .store
    (t := i64) (Arg.imm 0) (Arg.var qp_19.fst) (.ret (Arg.imm 1, ()))))) Blocks.nil) fun Js =>
    .jump Js.fst (Arg.var jInit, Arg.imm 0, Arg.imm 0, ())

private theorem vkst_wp_pass_j2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {P : Tup Val [i64, i64] → Mem 64 → Prop} {J : Cont [i64, i64]}
    {entry : Tup Cont [[i64, i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (he : ∀ J1 : Cont [i64, i64], (∀ xs ml, P xs ml → J1 xs ml) → wp Γ Q X (entry (J1, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]])
      (fun _ => Blocks.cons (fun x => .jump J (.var x.1, .var x.2.1, ())) Blocks.nil) entry) m :=
  wp_join_group P (fun _ _ _ h => hJ _ _ h) he

private theorem vkst_split_recover_post {Q : Post [i64]} {pSplits pInfo : BitVec 64}
    {outCap rc : Nat} {acc : List VkstSplitEvtModel} {R : Mem 64 → Prop} {mR m1 : Mem 64}
    (hRmR : R mR) (hAccCap : acc.length ≤ outCap)
    (hPost' : ∀ m', (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ R) m' →
      Q (BitVec.ofNat 64 rc, ()) m')
    (hM1Back : (VkstSplitEvtArrayAt pSplits acc ⋆
      VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length)) (outCap - acc.length) ⋆
      VkstWord64Slots pInfo 40 ⋆ Eq mR) m1) : Q (BitVec.ofNat 64 rc, ()) m1 := by
  apply hPost'
  have hRec := vkst_split_recover_slots pSplits acc outCap (VkstWord64Slots pInfo 40 ⋆ Eq mR) m1
    hAccCap (fperm% hM1Back)
  obtain ⟨m1a, _, hu1, hdj1, hS1, rfl⟩ := sep_iff.mp
    (fperm% hRec : ((VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40) ⋆ Eq mR) m1)
  have := sep_iff.mpr ⟨m1a, mR, hu1, hdj1, hS1, hRmR⟩; fperm this

private theorem vkst_split_cross_sign_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    {f0v f1v : Int} {pCross : Prop} {Jc : Cont []} {eNext : Expr Val Cont [i64]}
    (hf064 : vkstInI64 f0v) (hf164 : vkstInI64 f1v)
    (hCrT : (f0v = 0 ∨ f1v = 0 ∨ (f0v < 0 ∧ 0 < f1v) ∨ (0 < f0v ∧ f1v < 0)) → pCross)
    (hJc : ∀ xs ml, (m1 = ml ∧ pCross) → Jc xs ml)
    (hNoCross : (f0v ≠ 0 ∧ f1v ≠ 0 ∧ ¬(f0v < 0 ∧ 0 < f1v) ∧ ¬(0 < f0v ∧ f1v < 0)) →
      wp Γ Q X eNext m1) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var (BitVec.ofInt 64 f0v), .imm 0, ()))
      fun c0 => .jnz (.var c0.1) (.jump Jc ())
      (.let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var (BitVec.ofInt 64 f1v), .imm 0, ()))
        fun c1 => .jnz (.var c1.1) (.jump Jc ())
        (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eNext) Blocks.nil)
            (fun j3 =>
              .let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl) (.var (BitVec.ofInt 64 f0v), .imm 0, ()))
                fun c2 => .jnz (.var c2.1)
                  (.let_ (Op.mk (.cmp .slt i64 Ty.bool rfl)
                    (.var (BitVec.ofInt 64 f1v), .imm 0, ())) fun c3 =>
                    .jnz (.var c3.1) (.jump Jc ()) (.jump j3.1 ()))
                  (.jump j3.1 ()))) Blocks.nil)
          (fun j2 =>
            .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var (BitVec.ofInt 64 f0v), .imm 0, ()))
              fun c4 => .jnz (.var c4.1)
                (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl)
                  (.var (BitVec.ofInt 64 f1v), .imm 0, ())) fun c5 =>
                  .jnz (.var c5.1) (.jump Jc ()) (.jump j2.1 ()))
                (.jump j2.1 ()))))) m1 := by
  sym =>
  fsteps_nogrp
  · ftactic =>
      have h0 := (vkst_bv64_ofInt_eq_iff (b := 0) hf064 ⟨by decide, by decide⟩).mp hc
      exact ⟨rfl, hCrT (Or.inl h0)⟩
  · ftactic =>
      have h0 := (vkst_bv64_ofInt_eq_iff (b := 0) hf164 ⟨by decide, by decide⟩).mp hc
      exact ⟨rfl, hCrT (Or.inr (Or.inl h0))⟩
  · ftactic =>
      rename_i hne0
      have hf0ne : f0v ≠ 0 := fun h0 =>
        hne0 ((vkst_bv64_ofInt_eq_iff (b := 0) hf064 ⟨by decide, by decide⟩).mpr h0)
      have hf1ne : f1v ≠ 0 := fun h0 =>
        hc ((vkst_bv64_ofInt_eq_iff (b := 0) hf164 ⟨by decide, by decide⟩).mpr h0)
      apply wp_join_group (ts := []) (P := fun () mlc => m1 = mlc ∧ ¬(f0v < 0 ∧ 0 < f1v))
      · rintro _ ⟨⟩ _ ⟨rfl, hNot1⟩
        apply wp_join_group (ts := []) (P := fun () mlc => m1 = mlc ∧ ¬(0 < f0v ∧ f1v < 0))
        · rintro _ ⟨⟩ _ ⟨rfl, hNot2⟩; exact hNoCross ⟨hf0ne, hf1ne, hNot1, hNot2⟩
        · intro J3 hJ3
          dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
          refine ⟨fun hgt => ⟨fun hlt => ?_, fun hNlt => ?_⟩, fun hNgt => ?_⟩
          · have h0 := (vkst_bv64_slt_iff (a := 0) ⟨by decide, by decide⟩ hf064).mp hgt
            have h1 := (vkst_bv64_slt_iff (b := 0) hf164 ⟨by decide, by decide⟩).mp hlt
            exact hJc () m1 ⟨rfl, hCrT (Or.inr (Or.inr (Or.inr ⟨h0, h1⟩)))⟩
          · exact hJ3 () m1 ⟨rfl, fun ⟨_, h1⟩ =>
              absurd ((vkst_bv64_slt_iff (b := 0) hf164 ⟨by decide, by decide⟩).mpr h1)
                (by rw [show BitVec.ofInt 64 0 = (0 : BitVec 64) from rfl, hNlt]; decide)⟩
          · exact hJ3 () m1 ⟨rfl, fun ⟨h0, _⟩ =>
              absurd ((vkst_bv64_slt_iff (a := 0) ⟨by decide, by decide⟩ hf064).mpr h0)
                (by rw [show BitVec.ofInt 64 0 = (0 : BitVec 64) from rfl, hNgt]; decide)⟩
      · intro J2 hJ2
        dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
        refine ⟨fun hlt => ⟨fun hgt => ?_, fun hNgt => ?_⟩, fun hNlt => ?_⟩
        · have h0 := (vkst_bv64_slt_iff (b := 0) hf064 ⟨by decide, by decide⟩).mp hlt
          have h1 := (vkst_bv64_slt_iff (a := 0) ⟨by decide, by decide⟩ hf164).mp hgt
          exact hJc () m1 ⟨rfl, hCrT (Or.inr (Or.inr (Or.inl ⟨h0, h1⟩)))⟩
        · exact hJ2 () m1 ⟨rfl, fun ⟨_, h1⟩ =>
            absurd ((vkst_bv64_slt_iff (a := 0) ⟨by decide, by decide⟩ hf164).mpr h1)
              (by rw [show BitVec.ofInt 64 0 = (0 : BitVec 64) from rfl, hNgt]; decide)⟩
        · exact hJ2 () m1 ⟨rfl, fun ⟨h0, _⟩ =>
            absurd ((vkst_bv64_slt_iff (b := 0) hf064 ⟨by decide, by decide⟩).mpr h0)
              (by rw [show BitVec.ofInt 64 0 = (0 : BitVec 64) from rfl, hNlt]; decide)⟩

private theorem vkst_split_finish_ok {Q : Post [i64]} {pSplits pInfo nSp : BitVec 64}
    {outCap : Nat} {acc : List VkstSplitEvtModel} {R : Mem 64 → Prop} {mR ml : Mem 64}
    (hRmR : R mR) (hAccLen : acc.length = nSp.toNat) (_hAccCap : acc.length ≤ outCap)
    (_hCap64 : outCap < 2 ^ 64)
    (hPost' : ∀ m', (VkstSplitEvtArrayAt pSplits acc ⋆
      VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length)) (outCap - acc.length) ⋆
      VkstSplitOutAt pInfo acc.length ⋆ R) m' → Q (1#64, ()) m')
    (hMl : (VkstSplitEvtArrayAt pSplits acc ⋆
      VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length)) (outCap - acc.length) ⋆
      VkstWord64Slots pInfo 40 ⋆ Eq mR) ml) :
    storeOk ml i64 pInfo ∧
    storeOk (storeMem ml i64 pInfo nSp) i64 (pInfo + 8#64) ∧
    Q (1#64, ()) (storeMem (storeMem ml i64 pInfo nSp) i64 (pInfo + 8#64) (0 : BitVec 64)) := by
  have hSp2 : VkstWord64Slots pInfo 40 =
      (VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
       VkstWord64Slots (pInfo + 16#64) 38) := by
    have a1 := vkst_word64Slots_append pInfo 1 39
    have a2 := vkst_word64Slots_append (pInfo + 8#64) 1 38
    simp only [BitVec.add_assoc] at a2
    change VkstWord64Slots (pInfo + 8#64) 39 =
      (VkstWord64Slots (pInfo + 8#64) 1 ⋆ VkstWord64Slots (pInfo + 16#64) 38) at a2
    rw [a1, a2]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hSp2] at hMl
  obtain ⟨okN, mF1⟩ := vkst_word64Slots_one_store nSp
    (fperm% hMl : (VkstWord64Slots pInfo 1 ⋆ _) _)
  obtain ⟨okP, mF2⟩ := vkst_word64Slots_one_store (0 : BitVec 64)
    (fperm% mF1 : (VkstWord64Slots (pInfo + 8#64) 1 ⋆ _) _)
  have hnSpBv : nSp = BitVec.ofNat 64 acc.length :=
    BitVec.eq_of_toNat_eq (by rw [vkst_bv64_ofNat_toNat (by omega), hAccLen])
  refine ⟨okN, okP, ?_⟩
  apply hPost'
  have hCellEq : cell64 pInfo nSp = cell64 pInfo (BitVec.ofNat 64 acc.length) := by rw [hnSpBv]
  rw [hCellEq] at mF2
  obtain ⟨mFa, mFb, huF, hdjF, hOutC, hRestF⟩ := sep_iff.mp
    (fperm% mF2 : ((cell64 pInfo _ ⋆ cell64 (pInfo + 8#64) _ ⋆
      VkstWord64Slots (pInfo + 16#64) 38) ⋆
      (VkstSplitEvtArrayAt pSplits acc ⋆
       VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length))
         (outCap - acc.length) ⋆ Eq mR)) _)
  have hOutAt : VkstSplitOutAt pInfo acc.length mFa := ⟨by omega, hOutC⟩
  have hAllF := sep_iff.mpr ⟨mFa, mFb, huF, hdjF, hOutAt, hRestF⟩
  obtain ⟨mG1, _, huG, hdjG, hG, rfl⟩ := sep_iff.mp (fperm% hAllF : (_ ⋆ Eq mR) _)
  have := sep_iff.mpr ⟨mG1, mR, huG, hdjG, hG, hRmR⟩; fperm this

private theorem vkst_detect_split_loop3_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {sa sb : VkabSurfModel} {pSa pSb pSplits pInfo ptsPtr plPtr jInit : BitVec 64}
    {nPts nPlanes outCap : Nat} {pts : List VkstRatPt3Model} {planes : List VkstPlaneModel}
    {R : Mem 64 → Prop} {mR : Mem 64}
    (hTan : Γ.Has "brep_vkst_ssi_tangent_q" vkstSsiTangentQSpec)
    (hSaNe : pSa ≠ 0#64) (hSbNe : pSb ≠ 0#64) (hPtsNe : ptsPtr ≠ 0#64)
    (hInfoTanNe : pInfo + 16#64 ≠ 0#64) (hInfoTanNw : (pInfo + 16#64).toNat + 304 < 2 ^ 64)
    (hnPts64 : nPts < 2 ^ 64) (hnPl64 : nPlanes < 2 ^ 64) (hCap64 : outCap < 2 ^ 64)
    (hNP2 : nPts ≤ vkstMaxChain) (hNPlLe : nPlanes ≤ vkstMaxPlanes)
    (hPtsNw : ptsPtr.toNat + 32 * nPts < 2 ^ 64) (hPtsLen : pts.length = nPts)
    (hPtsRo : VkstRatPt3RoArrayAt ptsPtr pts mR) (hPlLen : planes.length = nPlanes)
    (hPlRo : ∀ j, (hj : j < nPlanes) →
      VkstPlaneRoAt (plPtr + BitVec.ofNat 64 (32 * j)) (planes[j]'(by omega)) mR)
    (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR) (hRmR : R mR)
    (hAllPl : ∀ pl ∈ planes, VkstPlaneValid pl)
    (hAllPt : ∀ pt ∈ pts, VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt)
    (hMem : (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ Eq mR) m)
    (hPostH : VkstHold (let (rc, evts) := vkstDetectSplitEval sa sb pts planes outCap
      if rc = vkstOk then
        ∀ m', (VkstSplitEvtArrayAt pSplits evts ⋆
          VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * evts.length))
            (outCap - evts.length) ⋆ VkstSplitOutAt pInfo evts.length ⋆ R) m' →
          Q (1#64, ()) m'
      else
        ∀ m', (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ R) m' →
          Q (BitVec.ofNat 64 rc, ()) m')) :
    wp Γ Q X (vkstDetectSplitLoop3Expr pSa pSb pSplits pInfo ptsPtr plPtr
      (BitVec.ofNat 64 nPts) (BitVec.ofNat 64 nPlanes) (BitVec.ofNat 64 outCap) jInit) m := by
  -- Loop 3: main split detection loop over k = 0..nPts-1
  apply vkst_wp_while_nat (ts := [i64, i64, i64])
    (I := fun (_, k, nSp, ()) ml => k.toNat ≤ nPts ∧
      ∃ acc : List VkstSplitEvtModel, acc.length = nSp.toNat ∧ acc.length ≤ outCap ∧
        (VkstSplitEvtArrayAt pSplits acc ⋆
         VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length)) (outCap - acc.length) ⋆
         VkstWord64Slots pInfo 40 ⋆ Eq mR) ml ∧
        vkstDetectSplitLoop sa sb pts planes outCap (nPts - k.toNat) k.toNat acc =
          vkstDetectSplitEval sa sb pts planes outCap)
    (V := fun (_, k, _, ()) _ => nPts - k.toNat)
  · refine ⟨by simp, [], rfl, by simp, ?_, by simp [vkstDetectSplitEval, hPtsLen]⟩
    simp only [VkstSplitEvtArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    fperm hMem
  · rintro _J3 ⟨_jL, k, nSp, ⟨⟩⟩ ml ⟨hkLe, acc, hAccLen, hAccCap, hMl, hLoopEq⟩ _ih3
    sym =>
    fsteps_nogrp
    · ftactic =>
        rw [Nat.mod_eq_of_lt hnPts64] at hc
        have hkLt : k.toNat < nPts := hc; have hIdx := vkst_split_idx_ptr (base := ptsPtr) (k := k)
        have hPtNe : ptsPtr + k * (32 : BitVec 64) ≠ 0#64 := fun h0 => by
          rw [hIdx] at h0; have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_add, vkst_bv64_ofNat_toNat (by omega),
            Nat.mod_eq_of_lt (by omega),
            show (0#64 : BitVec 64).toNat = 0 from rfl] at this
          have : ptsPtr.toNat = 0 := by omega
          exact hPtsNe (BitVec.eq_of_toNat_eq (by simpa using this))
        have hInfoSplit : (VkstWord64Slots (pInfo + 16#64) 38 ⋆
            (VkstWord64Slots pInfo 2 ⋆ VkstSplitEvtArrayAt pSplits acc ⋆
             VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length))
               (outCap - acc.length) ⋆ Eq mR)) ml := by
          have a := vkst_word64Slots_append pInfo 2 38
          rw [a] at hMl; fperm hMl
        obtain ⟨mA, mB, huAB, hdjAB, hTanSl, hRestAB⟩ := sep_iff.mp hInfoSplit
        have hLiftB : ∀ {t a v}, loadVal mR t a = some v → loadVal mB t a = some v := fun hld =>
          loadVal_frame (fperm% hRestAB : (Eq mR ⋆ _) mB) hld
        have hSaB : VkstSurfRoAt pSa sa mB :=
          vkst_surfRoAt_frame (fperm% hRestAB : (Eq mR ⋆ _) mB) hSaRo
        have hSbB : VkstSurfRoAt pSb sb mB :=
          vkst_surfRoAt_frame (fperm% hRestAB : (Eq mR ⋆ _) mB) hSbRo
        have hPtKR := hPtsRo k.toNat (by omega)
        have hPtKB : VkstRatPt3RoAt (ptsPtr + k * (32 : BitVec 64)) (pts[k.toNat]'(by omega)) mB :=
          by
          rw [hIdx]
          exact ⟨hPtKR.1, hPtKR.2.1, hPtKR.2.2.1, hPtKR.2.2.2.1,
            hLiftB hPtKR.2.2.2.2.1, hLiftB hPtKR.2.2.2.2.2.1,
            hLiftB hPtKR.2.2.2.2.2.2.1, hLiftB hPtKR.2.2.2.2.2.2.2⟩
        have hPtGetD : pts.getD k.toNat default = pts[k.toNat]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k.toNat <
            pts.length)]
        have hStepUnf : vkstDetectSplitLoop sa sb pts planes outCap (nPts - k.toNat) k.toNat acc =
            vkstDetectSplitLoop sa sb pts planes outCap ((nPts - k.toNat - 1) + 1) k.toNat acc := by
          rw [show (nPts - k.toNat - 1) + 1 = nPts - k.toNat by omega]
        rw [hStepUnf] at hLoopEq
        dsimp only [vkstDetectSplitLoop] at hLoopEq
        rw [hPtGetD] at hLoopEq
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTan
          dsimp only [vals, Arg.val, vkstSsiTangentQSpec]
          have hNotNullT : ¬(pSa = 0#64 ∨ pSb = 0#64 ∨ ptsPtr + k * (32 : BitVec 64) = 0#64 ∨
            pInfo + 16 = 0#64) := by
            rintro (h | h | h | h)
            · exact hSaNe h
            · exact hSbNe h
            · exact hPtNe h
            · exact hInfoTanNe h
          rw [ite_eq_right hNotNullT]
          refine ⟨sa, sb, pts[k.toNat]'(by omega),
            (VkstWord64Slots pInfo 2 ⋆ VkstSplitEvtArrayAt pSplits acc ⋆
             VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length))
               (outCap - acc.length) ⋆ Eq mR),
            mB, hRestAB, hInfoTanNw, hSaB, hSbB, hPtKB,
            sep_iff.mpr ⟨mA, mB, huAB, hdjAB, hTanSl, rfl⟩,
            Or.inl ⟨(hAllPt _ (List.getElem_mem _)).1, (hAllPt _ (List.getElem_mem _)).2, ?_⟩⟩
          cases hTanE : vkstSsiTangentEval sa sb (pts[k.toNat]'(by omega)) with
          | mk trc tout =>
            rw [hTanE] at hLoopEq
            dsimp only
            by_cases hTrcOk : trc = vkstOk
            · rw [ite_eq_left hTrcOk]
              intro m1 hm1
              have hTrcNe : ¬ (trc ≠ vkstOk) := fun h => h hTrcOk
              rw [ite_eq_right hTrcNe] at hLoopEq
              have hStatLd : loadVal m1 i64 (pInfo + 104#64) = some (BitVec.ofNat 64 tout.status) :=
                by
                obtain ⟨ma1, mb1, hu1, hdj1, hTO, hRest1⟩ := sep_iff.mp hm1
                have h0 := sep_iff.mpr ⟨ma1, mb1, hu1, hdj1, hTO.2.2.2.2.2.2.2.2.2.2.2.2, hRest1⟩
                have hOff : pInfo + 16#64 + 88#64 = pInfo + 104#64 := by rw [BitVec.add_assoc]; rfl
                simpa [hOff] using loadVal_cell64 (fperm% h0 : (cell64 (pInfo + 16#64 + 88#64) _ ⋆
                  _) m1)
              have hM1Back : (VkstSplitEvtArrayAt pSplits acc ⋆
                  VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length))
                    (outCap - acc.length) ⋆
                  VkstWord64Slots pInfo 40 ⋆ Eq mR) m1 := by
                have hs := vkst_word64Slots_of_tangentOutAt hm1
                have a := vkst_word64Slots_append pInfo 2 38
                have hs' : ((VkstWord64Slots pInfo 2 ⋆ VkstWord64Slots (pInfo + 16#64) 38) ⋆
                    VkstSplitEvtArrayAt pSplits acc ⋆
                    VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length))
                      (outCap - acc.length) ⋆ Eq mR) m1 := by fperm hs
                rw [← a] at hs'; fperm hs'
              have hStatN : (BitVec.ofNat 64 tout.status).toNat = tout.status := by
                obtain ⟨_, _, _, _, hTO, _⟩ := sep_iff.mp hm1
                exact vkst_bv64_ofNat_toNat hTO.2.2.2.2.2.2.2.2.2.1
              have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                vkst_bv64_add1_toNat (by omega)
              have hSubEq : nPts - k.toNat - 1 = nPts - (k + (1 : BitVec 64)).toNat := by
                rw [hk1]; omega
              sym =>
                fsteps_nogrp; ftactic =>
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (_, nSpN, ()) mlN => ∃ accN : List VkstSplitEvtModel,
                      accN.length = nSpN.toNat ∧ accN.length ≤ outCap ∧
                      (VkstSplitEvtArrayAt pSplits accN ⋆
                       VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * accN.length))
                         (outCap - accN.length) ⋆ VkstWord64Slots pInfo 40 ⋆ Eq mR) mlN ∧
                      vkstDetectSplitLoop sa sb pts planes outCap (nPts - (k +
                        (1 : BitVec 64)).toNat)
                        (k + (1 : BitVec 64)).toNat accN =
                        vkstDetectSplitEval sa sb pts planes outCap)
                  · rintro _ ⟨jN, nSpN, ⟨⟩⟩ mlN ⟨accN, hAL, hAC, hMN, hLE⟩
                    sym => fsteps_nogrp; ftactic =>
                      refine ⟨⟨by rw [hk1]; omega, accN, hAL, hAC, hMN, hLE⟩, by rw [hk1]; omega⟩
                  · intro Jstep hJstep
                    sym =>
                      fsteps_nogrp; ftactic => apply vkst_wp_load64 hStatLd
                      fsteps_nogrp
                      · ftactic =>
                          rename_i hStatEq
                          have hSing : tout.status = vkstTanSingular := by
                            have := congrArg BitVec.toNat hStatEq; rw [hStatN] at this; exact this
                          rw [ite_eq_left hSing] at hLoopEq
                          rw [Nat.mod_eq_of_lt hCap64] at hc
                          have hCapGe : outCap ≤ acc.length := by omega
                          rw [ite_eq_left hCapGe] at hLoopEq
                          rw [← hLoopEq] at hPostH
                          have hPost' := hPostH.val
                          dsimp only at hPost'
                          rw [ite_eq_right (by decide : vkstErrCapacity ≠ vkstOk)] at hPost'
                          exact vkst_split_recover_post hRmR hAccCap hPost' hM1Back
                      · ftactic =>
                          rename_i hStatEq
                          have hSing : tout.status = vkstTanSingular := by
                            have := congrArg BitVec.toNat hStatEq; rw [hStatN] at this; exact this
                          rw [ite_eq_left hSing] at hLoopEq
                          rw [Nat.mod_eq_of_lt hCap64] at hc
                          have hCapLt : acc.length < outCap := by omega
                          rw [ite_eq_right (by omega : ¬ outCap ≤ acc.length)] at hLoopEq
                          have hSpIdx := vkst_split_idx_ptr (base := pSplits) (k := nSp)
                          have hAccLen' : 32 * nSp.toNat = 32 * acc.length := by omega
                          obtain ⟨ok0, ok1, ok2, ok3, hSt⟩ :=
                            vkst_splitEvt_store_one pSplits acc outCap ⟨k.toNat, vkstSplitSingular,
                              0, 0⟩
                              (VkstWord64Slots pInfo 40 ⋆ Eq mR) m1 hCapLt
                              k.isLt (by dsimp only; decide) (by dsimp only; decide)
                              (by dsimp only; decide) (fperm% hM1Back)
                          have hkBv : BitVec.ofNat 64 k.toNat = k :=
                            BitVec.eq_of_toNat_eq (vkst_bv64_ofNat_toNat k.isLt)
                          sym =>
                            fsteps_nogrp; ftactic =>
                              rw [hSpIdx, hAccLen', ← hkBv]; apply vkst_wp_store64 ok0
                            fsteps_nogrp; ftactic =>
                              rw [hSpIdx, hAccLen']; apply vkst_wp_store64 ok1
                            fsteps_nogrp; ftactic =>
                              rw [hSpIdx, hAccLen']; apply vkst_wp_store64 ok2
                            fsteps_nogrp; ftactic =>
                              rw [hSpIdx, hAccLen']; apply vkst_wp_store64 ok3
                            fsteps_nogrp; ftactic =>
                              refine ⟨acc ++ [⟨k.toNat, vkstSplitSingular, 0, 0⟩],
                                by simp only [List.length_append, List.length_singleton, hAccLen]
                                   rw [vkst_bv64_add1_toNat (by omega)],
                                by simp; omega, by fperm hSt, by rw [← hSubEq, hk1]; exact hLoopEq⟩
                      · ftactic =>
                          have hNoSing : tout.status ≠ vkstTanSingular := fun heq =>
                            hc (by rw [heq]; rfl)
                          rw [ite_eq_right hNoSing] at hLoopEq
                          apply vkst_wp_pass_j2 hJstep; intro Jstep2 hJstep2
                          sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rw [Nat.mod_eq_of_lt hnPts64, show (1 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)] at hc
                              have hk1Lt : k.toNat + 1 < pts.length := by omega
                              rw [ite_eq_left hk1Lt] at hLoopEq
                              have hPt1GetD : pts.getD (k.toNat + 1) default = pts[k.toNat +
                                1]'hk1Lt := by
                                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1Lt]
                              rw [hPt1GetD] at hLoopEq
                              have hLift1 : ∀ {t a v}, loadVal mR t a = some v → loadVal m1 t a =
                                some v := fun hld =>
                                loadVal_frame (fperm% hM1Back : (Eq mR ⋆ _) m1) hld
                              have hPt1R := hPtsRo (k.toNat + 1) hk1Lt
                              have hIdx1 : ptsPtr + (k + (1 : BitVec 64)) * (32 : BitVec 64) =
                                ptsPtr + BitVec.ofNat 64 (32 * (k.toNat + 1)) := by
                                rw [vkst_split_idx_ptr (base := ptsPtr) (k := k +
                                  (1 : BitVec 64)), hk1]
                              have hPt0V := hAllPt _ (List.getElem_mem (l := pts) (n := k.toNat) (by
                                omega))
                              have hPt1V := hAllPt _ (List.getElem_mem (l := pts) (n := k.toNat +
                                1) hk1Lt)
                              rcases hPtKR with ⟨_, _, _, _, l0x, l0y, l0z, l0q⟩
                              rcases hPt1R with ⟨_, _, _, _, l1x, l1y, l1z, l1q⟩
                              sym =>
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_load64 (hLift1 (by rw [hIdx]; exact l0x))
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_load64 (hLift1 (by rw [hIdx]; exact l0y))
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_load64 (hLift1 (by rw [hIdx]; exact l0z))
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_load64 (hLift1 (by rw [hIdx]; exact l0q))
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_load64 (hLift1 (by rw [hIdx1]; exact l1x))
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_load64 (hLift1 (by rw [hIdx1]; exact l1y))
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_load64 (hLift1 (by rw [hIdx1]; exact l1z))
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_load64 (hLift1 (by rw [hIdx1]; exact l1q))
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_pass_j2 hJstep2; intro Jstep3 hJstep3
                                  -- Inner loop over j = 0..nPlanes-1 searching for crossing plane
                                  apply vkst_wp_while_nat (ts := [i64])
                                    (I := fun (j, ()) mlj => m1 = mlj ∧ j.toNat ≤ nPlanes ∧
                                      vkstFindCrossPlane.go (pts[k.toNat]'(by omega)) (pts[k.toNat +
                                        1]'hk1Lt) j.toNat (planes.drop j.toNat) =
                                        vkstFindCrossPlane planes (pts[k.toNat]'(by omega))
                                          (pts[k.toNat + 1]'hk1Lt))
                                    (V := fun (j, ()) _ => nPlanes - j.toNat)
                                  · exact ⟨rfl, by simp, by simp [vkstFindCrossPlane]⟩
                                  · rintro _Jj ⟨j, ⟨⟩⟩ _ ⟨rfl, hjLe, hFindEq⟩ _ihj
                                    sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rw [Nat.mod_eq_of_lt hnPl64] at hc
                                        have hjLt : j.toNat < nPlanes := hc
                                        have hplJ := hPlRo j.toNat hjLt
                                        have hPlIdx := vkst_split_idx_ptr (base := plPtr) (k := j)
                                        have hPlV :=
                                          hAllPl _ (List.getElem_mem (l := planes) (n := j.toNat)
                                          (by omega))
                                        obtain ⟨hf0Bv, hf064⟩ :=
                                          vkst_plane_eval_bv (planes[j.toNat]'(by omega))
                                          (pts[k.toNat]'(by omega)) hPlV
                                          ⟨hPt0V.1.2.1, hPt0V.1.2.2.1, hPt0V.1.2.2.2.2.1,
                                            hPt0V.1.2.2.2.2.2.1, hPt0V.1.2.2.2.2.2.2⟩
                                        obtain ⟨hf1Bv, hf164⟩ :=
                                          vkst_plane_eval_bv (planes[j.toNat]'(by omega))
                                          (pts[k.toNat + 1]'hk1Lt) hPlV
                                          ⟨hPt1V.1.2.1, hPt1V.1.2.2.1, hPt1V.1.2.2.2.2.1,
                                            hPt1V.1.2.2.2.2.2.1, hPt1V.1.2.2.2.2.2.2⟩
                                        have hStepF :=
                                          vkst_findCrossPlane_drop_step planes (pts[k.toNat]'(by
                                          omega)) (pts[k.toNat + 1]'hk1Lt) j.toNat (by omega)
                                        rw [hStepF] at hFindEq
                                        rcases hplJ with ⟨_, _, _, _, la, lb, lc, ld⟩
                                        sym =>
                                          fsteps_nogrp; ftactic =>
                                            apply vkst_wp_load64 (hLift1 (by rw [hPlIdx]; exact la))
                                          fsteps_nogrp; ftactic =>
                                            apply vkst_wp_load64 (hLift1 (by rw [hPlIdx]; exact lb))
                                          fsteps_nogrp; ftactic =>
                                            apply vkst_wp_load64 (hLift1 (by rw [hPlIdx]; exact lc))
                                          fsteps_nogrp; ftactic =>
                                            apply vkst_wp_load64 (hLift1 (by rw [hPlIdx]; exact ld))
                                          fsteps_nogrp; ftactic =>
                                            rw [hf0Bv, hf1Bv]
                                            let f0v :=
                                              vkstPlaneEvalQ (planes[j.toNat]'(by omega))
                                              (pts[k.toNat]'(by omega))
                                            let f1v :=
                                              vkstPlaneEvalQ (planes[j.toNat]'(by omega))
                                              (pts[k.toNat + 1]'hk1Lt)
                                            have hCrT : (f0v = 0 ∨ f1v = 0 ∨ (f0v < 0 ∧ 0 < f1v) ∨
                                              (0 < f0v ∧ f1v < 0)) →
                                                vkstPlaneCrossesB (planes[j.toNat]'(by omega))
                                                  (pts[k.toNat]'(by omega)) (pts[k.toNat +
                                                  1]'hk1Lt) = true :=
                                              fun h =>
                                                by unfold vkstPlaneCrossesB; exact decide_eq_true h
                                            have hCrF : (f0v ≠ 0 ∧ f1v ≠ 0 ∧ ¬(f0v < 0 ∧ 0 < f1v) ∧
                                              ¬(0 < f0v ∧ f1v < 0)) →
                                                vkstPlaneCrossesB (planes[j.toNat]'(by omega))
                                                  (pts[k.toNat]'(by omega)) (pts[k.toNat +
                                                  1]'hk1Lt) = false :=
                                              fun ⟨h1, h2, h3, h4⟩ => by
                                                unfold vkstPlaneCrossesB; apply decide_eq_false
                                                rintro (ha | hb | hc' | hd)
                                                · exact h1 ha
                                                · exact h2 hb
                                                · exact h3 hc'
                                                · exact h4 hd
                                            apply wp_join_group (ts := []) (P := fun () mlc => m1 =
                                              mlc ∧
                                              vkstPlaneCrossesB (planes[j.toNat]'(by omega))
                                                (pts[k.toNat]'(by omega)) (pts[k.toNat + 1]'hk1Lt) =
                                                true)
                                            rotate_left
                                            · intro Jc hJc
                                              exact vkst_split_cross_sign_wp hf064 hf164 hCrT hJc
                                                fun hNc => by
                                                  have hNoCross := hCrF hNc
                                                  rw [hNoCross] at hFindEq
                                                  have hj1 : (j + (1 : BitVec 64)).toNat =
                                                    j.toNat + 1 := vkst_bv64_add1_toNat (by omega)
                                                  sym => fsteps_nogrp; ftactic =>
                                                    exact ⟨⟨rfl, by rw [hj1]; omega,
                                                      by rw [hj1]; exact hFindEq⟩,
                                                      by rw [hj1]; omega⟩
                                            rintro _ ⟨⟩ _ ⟨rfl, hCross⟩
                                            rw [hCross, ite_eq_left rfl] at hFindEq
                                            rw [← hFindEq] at hLoopEq; dsimp only at hLoopEq
                                            sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                rw [Nat.mod_eq_of_lt hCap64] at hc
                                                have hCG : outCap ≤ acc.length := by omega
                                                rw [ite_eq_left hCG] at hLoopEq
                                                rw [← hLoopEq] at hPostH
                                                have hPost' := hPostH.val; dsimp only at hPost'
                                                rw [ite_eq_right (by decide : vkstErrCapacity ≠
                                                  vkstOk)] at hPost'
                                                exact vkst_split_recover_post hRmR hAccCap hPost'
                                                  hM1Back
                                            · ftactic =>
                                                rw [Nat.mod_eq_of_lt hCap64] at hc
                                                have hCapLt : acc.length < outCap := by omega
                                                rw [ite_eq_right (by omega : ¬ outCap ≤ acc.length)]
                                                  at hLoopEq
                                                have hSpIdx :=
                                                  vkst_split_idx_ptr (base := pSplits) (k := nSp)
                                                have hAccLen' : 32 * nSp.toNat =
                                                  32 * acc.length := by omega
                                                obtain ⟨ok0, ok1, ok2, ok3, hSt⟩ :=
                                                  vkst_splitEvt_store_one pSplits acc outCap
                                                    ⟨k.toNat, vkstSplitPlaneCross, j.toNat, 0⟩
                                                    (VkstWord64Slots pInfo 40 ⋆ Eq mR) m1 hCapLt
                                                    k.isLt (by dsimp only; decide) j.isLt
                                                    (by dsimp only; decide) (fperm% hM1Back)
                                                have hkBv : BitVec.ofNat 64 k.toNat = k :=
                                                  BitVec.eq_of_toNat_eq (vkst_bv64_ofNat_toNat
                                                  k.isLt)
                                                have hjBv : BitVec.ofNat 64 j.toNat = j :=
                                                  BitVec.eq_of_toNat_eq (vkst_bv64_ofNat_toNat
                                                  j.isLt)
                                                sym =>
                                                  fsteps_nogrp; ftactic =>
                                                    rw [hSpIdx, hAccLen', ← hkBv]
                                                    apply vkst_wp_store64 ok0
                                                  fsteps_nogrp; ftactic =>
                                                    rw [hSpIdx, hAccLen']; apply vkst_wp_store64 ok1
                                                  fsteps_nogrp; ftactic =>
                                                    rw [hSpIdx, hAccLen', ← hjBv]
                                                    apply vkst_wp_store64 ok2
                                                  fsteps_nogrp; ftactic =>
                                                    rw [hSpIdx, hAccLen']; apply vkst_wp_store64 ok3
                                                  fsteps_nogrp; ftactic =>
                                                    refine ⟨acc ++ [⟨k.toNat, vkstSplitPlaneCross,
                                                      j.toNat, 0⟩],
                                                      by simp only [List.length_append,
                                                        List.length_singleton, hAccLen]
                                                         rw [vkst_bv64_add1_toNat (by omega)],
                                                      by simp; omega, by fperm hSt, by
                                                        rw [← hSubEq, hk1]; exact hLoopEq⟩
                                    · ftactic =>
                                        rw [Nat.mod_eq_of_lt hnPl64] at hc
                                        have hjEnd : j.toNat = planes.length := by omega
                                        rw [hjEnd, vkst_findCrossPlane_drop_end] at hFindEq
                                        rw [← hFindEq] at hLoopEq; dsimp only at hLoopEq
                                        exact ⟨acc, hAccLen, hAccCap, hM1Back, by
                                          rw [← hSubEq, hk1]; exact hLoopEq⟩
                          · ftactic =>
                              rw [Nat.mod_eq_of_lt hnPts64, show (1 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)] at hc
                              rw [ite_eq_right (by omega : ¬ k.toNat + 1 < pts.length)] at hLoopEq
                              exact ⟨acc, hAccLen, hAccCap, hM1Back, by
                                rw [← hSubEq, hk1]; exact hLoopEq⟩
            · rw [ite_eq_right hTrcOk]
              intro m1 hm1
              have hTrc6 : trc = vkstErrCertFail := by
                unfold vkstSsiTangentEval at hTanE; dsimp only at hTanE
                split at hTanE
                · cases hTanE; rfl
                · cases hTanE; exact absurd rfl hTrcOk
              subst hTrc6
              rw [ite_eq_left (fun h => hTrcOk h)] at hLoopEq
              rw [← hLoopEq] at hPostH
              have hPost' := hPostH.val; dsimp only at hPost'
              rw [ite_eq_right hTrcOk] at hPost'
              sym => fsteps_nogrp; ftactic =>
                have a := vkst_word64Slots_append pInfo 2 38
                have hm1' : (VkstSplitEvtArrayAt pSplits acc ⋆
                    VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length))
                      (outCap - acc.length) ⋆
                    VkstWord64Slots pInfo 40 ⋆ Eq mR) m1 := by
                  have hs' : ((VkstWord64Slots pInfo 2 ⋆ VkstWord64Slots (pInfo + 16#64) 38) ⋆
                      VkstSplitEvtArrayAt pSplits acc ⋆
                      VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * acc.length))
                        (outCap - acc.length) ⋆ Eq mR) m1 := by fperm hm1
                  rw [← a] at hs'; fperm hs'
                have hRec := vkst_split_recover_slots pSplits acc outCap
                  (VkstWord64Slots pInfo 40 ⋆ Eq mR) m1 hAccCap (fperm% hm1')
                obtain ⟨m1a, _, hu1, hdj1, hS1, rfl⟩ := sep_iff.mp
                  (fperm% hRec : ((VkstSplitEvtSlots pSplits outCap ⋆
                    VkstWord64Slots pInfo 40) ⋆ Eq mR) m1)
                have := sep_iff.mpr ⟨m1a, mR, hu1, hdj1, hS1, hRmR⟩; fperm this
    · ftactic =>
        rw [Nat.mod_eq_of_lt hnPts64] at hc
        have hkEnd : nPts - k.toNat = 0 := by omega
        rw [hkEnd] at hLoopEq; dsimp only [vkstDetectSplitLoop] at hLoopEq
        rw [← hLoopEq] at hPostH
        have hPost' := hPostH.val; dsimp only at hPost'
        rw [ite_eq_left rfl] at hPost'
        obtain ⟨okN, okP, hDone⟩ :=
          vkst_split_finish_ok hRmR hAccLen hAccCap hCap64 hPost' hMl
        sym =>
          fsteps_nogrp; ftactic => apply vkst_wp_store64 okN
          fsteps_nogrp; ftactic => apply vkst_wp_store64 okP
          fsteps_nogrp; ftactic => exact hDone

/-- 18. `brep_vkst_detect_branch_and_split` [EXPORT]: exact branch/plane splitter WP. -/
public theorem vkst_detect_branch_and_split_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkst_check_surf" vkstCheckSurfSpec)
    (hTan : Γ.Has "brep_vkst_ssi_tangent_q" vkstSsiTangentQSpec) :
    ∀ xs m Q X, vkstDetectBranchAndSplitSpec xs m Q X →
      Func.wp Γ brep_vkst_detect_branch_and_split.body xs m Q X := by
  dsimp [brep_vkst_detect_branch_and_split, vkstDetectBranchAndSplitSpec]
  rintro ⟨pSa, pSb, pInp, pSplits, pInfo, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pSa = 0#64 ∨ pSb = 0#64 ∨ pInp = 0#64 ∨ pSplits = 0#64 ∨ pInfo = 0#64
  · rw [ite_eq_left hNull] at hPre
    unfold Func.wp brep_vkst_detect_branch_and_split_body
    rcases hNull with rfl | rfl | rfl | rfl | rfl <;> sym => fsteps_nogrp
  rw [ite_eq_right hNull] at hPre
  have hSaNe : pSa ≠ 0#64 := fun h => hNull (Or.inl h)
  have hSbNe : pSb ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
  have hInfoNe : pInfo ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨sa, sb, ptsPtr, plPtr, nPts, nPlanes, outCap, pad, pts, planes, R, mR,
    hRmR, hInfoNw, hSaRo, hSbRo, hInpRo, hPtsArr, hPlArr, hPlZero, hMem, hDisj⟩ := hPre
  dsimp only at hInfoNw hSaRo hSbRo hInpRo hPtsArr hPlArr hPlZero hMem hDisj
  let inputsValid : Prop :=
    ptsPtr ≠ 0#64 ∧ 2 ≤ nPts ∧ nPts ≤ vkstMaxChain ∧ nPlanes ≤ vkstMaxPlanes ∧
    (0 < nPlanes → plPtr ≠ 0#64) ∧ VkabSurfValid sa ∧ VkabSurfValid sb ∧
    (∀ pl ∈ planes, VkstPlaneValid pl) ∧
    (∀ pt ∈ pts, VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt)
  have hHold : VkstHold (
      (¬ inputsValid ∧ Q (3#64, ()) m) ∨
      (inputsValid ∧
        let (rc, evts) := vkstDetectSplitEval sa sb pts planes outCap
        if rc = vkstOk then
          ∀ m', (VkstSplitEvtArrayAt pSplits evts ⋆
            VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * evts.length))
              (outCap - evts.length) ⋆ VkstSplitOutAt pInfo evts.length ⋆ R) m' →
            Q (1#64, ()) m'
        else
          ∀ m', (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ R) m' →
            Q (BitVec.ofNat 64 rc, ()) m')) := ⟨hDisj⟩
  clear hDisj
  have hFail3 : VkstHold (¬ inputsValid → Q (3#64, ()) m) :=
    ⟨fun hN => hHold.val.elim (fun h => h.2) (fun h => absurd h.1 hN)⟩
  have hLiftRo : ∀ {t a v}, loadVal mR t a = some v → loadVal m t a = some v := fun hld =>
    loadVal_frame (fperm% hMem : (Eq mR ⋆ _) m) hld
  have hSaM : VkstSurfRoAt pSa sa m := vkst_surfRoAt_frame (fperm% hMem : (Eq mR ⋆ _) m) hSaRo
  have hSbM : VkstSurfRoAt pSb sb m := vkst_surfRoAt_frame (fperm% hMem : (Eq mR ⋆ _) m) hSbRo
  rcases hInpRo with ⟨hnPts64, hnPl64, hCap64, _, lPtsP, lNPts, lPlP, lNPl, lCap, _⟩
  unfold Func.wp brep_vkst_detect_branch_and_split_body
  sym =>
  fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lPtsP)
  fsteps_nogrp
  · ftactic => exact hFail3.val fun h => h.1 hc
  · ftactic =>
    have hPtsNe : ptsPtr ≠ 0#64 := hc
    sym =>
    fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lNPts)
    fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lNPl)
    fsteps_nogrp
    · ftactic =>
        rw [Nat.mod_eq_of_lt hnPts64, show (2 : BitVec 64).toNat = 2 from rfl] at hc
        exact hFail3.val fun h => by have := h.2.1; omega
    · ftactic =>
        rw [Nat.mod_eq_of_lt hnPts64, show (257 : BitVec 64).toNat = 257 from rfl] at hc
        exact hFail3.val fun h => by have := h.2.2.1; omega
    · ftactic =>
        rw [Nat.mod_eq_of_lt hnPl64, show (64 : BitVec 64).toNat = 64 from rfl] at hc
        exact hFail3.val fun h => by have := h.2.2.2.1; omega
    · ftactic =>
      rename_i hnPtsGe2 hnPtsLe
      have hNP1 : 2 ≤ nPts := by
        rw [Nat.mod_eq_of_lt hnPts64, show (2 : BitVec 64).toNat = 2 from rfl] at hnPtsGe2; omega
      have hNP2 : nPts ≤ vkstMaxChain := by
        rw [Nat.mod_eq_of_lt hnPts64, show (257 : BitVec 64).toNat = 257 from rfl] at hnPtsLe
        change nPts ≤ 257; omega
      have hNPlLe : nPlanes ≤ vkstMaxPlanes := by
        rw [Nat.mod_eq_of_lt hnPl64, show (64 : BitVec 64).toNat = 64 from rfl] at hc
        change nPlanes ≤ 64; omega
      obtain ⟨hPtsNw, hPtsLen, hPtsRo⟩ := hPtsArr ⟨hPtsNe, hNP1, hNP2⟩
      sym =>
      fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ (0 < nPlanes → plPtr ≠ 0#64))
        rotate_left
        · intro _ _
          sym =>
          fsteps_nogrp
          · ftactic =>
              sym =>
              fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lPlP)
              fsteps_nogrp
              · ftactic =>
                  rw [Nat.mod_eq_of_lt hnPl64, show (0 : BitVec 64).toNat = 0 from rfl] at *
                  exact hFail3.val fun h => h.2.2.2.2.1 (by omega) hc
              · ftactic => exact ⟨rfl, fun _ => hc⟩
          · ftactic =>
              rw [Nat.mod_eq_of_lt hnPl64, show (0 : BitVec 64).toNat = 0 from rfl] at hc
              exact ⟨rfl, fun h => by omega⟩
        rintro _ ⟨⟩ _ ⟨rfl, hPlNeOfPos⟩
        have hPlLen : planes.length = nPlanes := by
          by_cases h0 : nPlanes = 0
          · rw [hPlZero h0, h0]; rfl
          · exact (hPlArr ⟨by omega, hNPlLe, hPlNeOfPos (by omega)⟩).1
        have hPlRo : ∀ j, (hj : j < nPlanes) →
            VkstPlaneRoAt (plPtr + BitVec.ofNat 64 (32 * j)) (planes[j]'(by omega)) mR := by
          intro j hj
          have h0 : 0 < nPlanes := by omega
          exact (hPlArr ⟨h0, hNPlLe, hPlNeOfPos h0⟩).2 j (by omega)
        sym =>
        fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hChk
          dsimp only [vals, Arg.val, vkstCheckSurfSpec]
          rw [ite_eq_right hSaNe]; refine ⟨sa, hSaM, fun rcA _ hIffA => ?_⟩
          sym =>
          fsteps_nogrp
          · ftactic => exact hFail3.val fun h => hc (hIffA.mpr h.2.2.2.2.2.1)
          · ftactic =>
            have hSaV : VkabSurfValid sa := hIffA.mp hc
            sym =>
            fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hChk
              dsimp only [vals, Arg.val, vkstCheckSurfSpec]
              rw [ite_eq_right hSbNe]; refine ⟨sb, hSbM, fun rcB _ hIffB => ?_⟩
              sym =>
              fsteps_nogrp
              · ftactic => exact hFail3.val fun h => hc (hIffB.mpr h.2.2.2.2.2.2.1)
              · ftactic =>
                have hSbV : VkabSurfValid sb := hIffB.mp hc
                sym =>
                fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lPlP)
                fsteps_nogrp; ftactic =>
                  -- Loop 1: validate planes[0..nPlanes-1]
                  apply vkst_wp_while_nat (ts := [i64])
                    (I := fun (j, ()) ml => m = ml ∧ ∃ _ : j.toNat ≤ nPlanes,
                      ∀ i, (hi : i < j.toNat) → VkstPlaneValid (planes[i]'(by omega)))
                    (V := fun (j, ()) _ => nPlanes - j.toNat)
                  · exact ⟨rfl, by simp, fun i hi => by simp at hi⟩
                  · rintro _J1 ⟨j, ⟨⟩⟩ _ ⟨rfl, hjLe, hjOk⟩ _ih1
                    sym =>
                    fsteps_nogrp
                    · ftactic =>
                      rw [Nat.mod_eq_of_lt hnPl64] at hc
                      have hjLt : j.toNat < nPlanes := hc
                      have hpl := hPlRo j.toNat hjLt
                      have hIdx := vkst_split_idx_ptr (base := plPtr) (k := j)
                      have hMemPl : ∀ pl, pl = planes[j.toNat]'(by omega) → pl ∈ planes :=
                        fun _ heq => heq ▸ List.getElem_mem _
                      rcases hpl with ⟨hpa1, hpa2, hpa3, hpd, lpa1, lpa2, lpa3, lpd⟩
                      sym =>
                      fsteps_nogrp; ftactic =>
                        apply vkst_wp_load64 (hLiftRo (by rw [hIdx]; exact lpa1))
                      fsteps_nogrp; ftactic =>
                        apply vkst_wp_load64 (hLiftRo (by rw [hIdx]; exact lpa2))
                      fsteps_nogrp; ftactic =>
                        apply vkst_wp_load64 (hLiftRo (by rw [hIdx]; exact lpa3))
                      fsteps_nogrp; ftactic =>
                        apply vkst_wp_load64 (hLiftRo (by rw [hIdx]; exact lpd))
                      fsteps_nogrp
                      · ftactic =>
                          exact hFail3.val fun h =>
                            vkst_bv64_shift_fail hpa1 (B := 1024) (by omega) hc
                              (h.2.2.2.2.2.2.2.1 _ (hMemPl _ rfl)).1
                      · ftactic =>
                          exact hFail3.val fun h =>
                            vkst_bv64_shift_fail hpa2 (B := 1024) (by omega) hc
                              (h.2.2.2.2.2.2.2.1 _ (hMemPl _ rfl)).2.1
                      · ftactic =>
                          exact hFail3.val fun h =>
                            vkst_bv64_shift_fail hpa3 (B := 1024) (by omega) hc
                              (h.2.2.2.2.2.2.2.1 _ (hMemPl _ rfl)).2.2.1
                      · ftactic =>
                          exact hFail3.val fun h =>
                            vkst_bv64_shift_fail hpd (B := 268435456) (by omega) hc
                              (h.2.2.2.2.2.2.2.1 _ (hMemPl _ rfl)).2.2.2.1
                      · ftactic =>
                        rename_i haxO hayO hazO
                        have haxB : vkstInPlaneA (planes[j.toNat]'(by omega)).ax :=
                          vkst_bv64_shift_ok hpa1 (B := 1024) (by omega) haxO
                        have hayB : vkstInPlaneA (planes[j.toNat]'(by omega)).ay :=
                          vkst_bv64_shift_ok hpa2 (B := 1024) (by omega) hayO
                        have hazB : vkstInPlaneA (planes[j.toNat]'(by omega)).az :=
                          vkst_bv64_shift_ok hpa3 (B := 1024) (by omega) hazO
                        have hdB : vkstInPlaneD (planes[j.toNat]'(by omega)).d :=
                          vkst_bv64_shift_ok hpd (B := 268435456) (by omega) hc
                        have hj1 : (j + (1 : BitVec 64)).toNat = j.toNat + 1 :=
                          vkst_bv64_add1_toNat (by omega)
                        apply vkst_wp_zero3_ret hpa1 hpa2 hpa3 (fun h0 =>
                          hFail3.val fun h => (h.2.2.2.2.2.2.2.1 _ (hMemPl _ rfl)).2.2.2.2 h0)
                        intro hNzP
                        dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                        apply _ih1
                        refine ⟨⟨rfl, by rw [hj1]; omega, fun i hi => ?_⟩,
                          by dsimp only; rw [hj1]; omega⟩
                        rw [hj1] at hi
                        by_cases hlt : i < j.toNat
                        · exact hjOk i hlt
                        · have heq : i = j.toNat := by omega
                          subst heq; exact ⟨haxB, hayB, hazB, hdB, hNzP⟩
                    · ftactic =>
                      rw [Nat.mod_eq_of_lt hnPl64] at hc
                      have hAllPl : ∀ pl ∈ planes, VkstPlaneValid pl := by
                        intro pl hmem; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
                        exact hjOk i (by omega)
                      sym =>
                      fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lPtsP)
                      fsteps_nogrp; ftactic =>
                        -- Loop 2: validate pts[0..nPts-1]
                        apply vkst_wp_while_nat (ts := [i64])
                          (I := fun (k, ()) ml => m = ml ∧ ∃ _ : k.toNat ≤ nPts,
                            ∀ i, (hi : i < k.toNat) →
                              VkstSurfEvalQValid sa (pts[i]'(by omega)) ∧
                              VkstSurfEvalQValid sb (pts[i]'(by omega)))
                          (V := fun (k, ()) _ => nPts - k.toNat)
                        · exact ⟨rfl, by simp, fun i hi => by simp at hi⟩
                        · rintro _J2 ⟨k, ⟨⟩⟩ _ ⟨rfl, hkLe, hkOk⟩ _ih2
                          sym =>
                          fsteps_nogrp
                          · ftactic =>
                            rw [Nat.mod_eq_of_lt hnPts64] at hc
                            have hkLt : k.toNat < nPts := hc
                            have hpt := hPtsRo k.toNat (by omega)
                            have hIdx := vkst_split_idx_ptr (base := ptsPtr) (k := k)
                            have hMemPt : pts[k.toNat]'(by omega) ∈ pts := List.getElem_mem _
                            rcases hpt with ⟨hpx, hpy, hpz, hpq, lpx, lpy, lpz, lpq⟩
                            have hqN := vkst_bv64_ofNat_toNat hpq
                            sym =>
                            fsteps_nogrp; ftactic =>
                              apply vkst_wp_load64 (hLiftRo (by rw [hIdx]; exact lpq))
                            fsteps_nogrp
                            · ftactic =>
                                have h0 : (pts[k.toNat]'(by omega)).q = 0 := by
                                  have := congrArg BitVec.toNat hc; rw [hqN] at this; exact this
                                exact hFail3.val fun h => by
                                  have := (h.2.2.2.2.2.2.2.2 _ hMemPt).1.2.1; omega
                            · ftactic =>
                                rw [Nat.mod_eq_of_lt hpq,
                                  show (256 : BitVec 64).toNat = 256 from rfl] at hc
                                exact hFail3.val fun h => by
                                  have := (h.2.2.2.2.2.2.2.2 _ hMemPt).1.2.2.1
                                  change _ ≤ 256 at this; omega
                            · ftactic =>
                              rename_i hqNe0
                              have hq1 : 1 ≤ (pts[k.toNat]'(by omega)).q := by
                                have : (pts[k.toNat]'(by omega)).q ≠ 0 :=
                                  fun hz => hqNe0 (by rw [hz]; rfl)
                                omega
                              have hq2 : (pts[k.toNat]'(by omega)).q ≤ 256 := by
                                rw [Nat.mod_eq_of_lt hpq,
                                  show (256 : BitVec 64).toNat = 256 from rfl] at hc
                                omega
                              have hMulA : (pts[k.toNat]'(by omega)).q * sa.frameScale < 2 ^ 64 :=
                                by
                                have := hSaV.2.2.2.1; unfold vkabFrameScaleMax at this
                                have := Nat.mul_le_mul hq2 this; omega
                              have hMulB : (pts[k.toNat]'(by omega)).q * sb.frameScale < 2 ^ 64 :=
                                by
                                have := hSbV.2.2.2.1; unfold vkabFrameScaleMax at this
                                have := Nat.mul_le_mul hq2 this; omega
                              sym =>
                              fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo hSaRo.2.2.2.1)
                              fsteps_nogrp
                              · ftactic =>
                                  rw [Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hSaRo.1.2.2.1,
                                    Nat.mod_eq_of_lt hMulA,
                                    show (4096 : BitVec 64).toNat = 4096 from rfl] at hc
                                  exact hFail3.val fun h => by
                                    have := (h.2.2.2.2.2.2.2.2 _ hMemPt).1.2.2.2.1
                                    change _ ≤ 4096 at this; omega
                              · ftactic =>
                                have hqsA :
                                    (pts[k.toNat]'(by omega)).q * sa.frameScale ≤ vkstMaxQS := by
                                  rw [Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hSaRo.1.2.2.1,
                                    Nat.mod_eq_of_lt hMulA,
                                    show (4096 : BitVec 64).toNat = 4096 from rfl] at hc
                                  change _ ≤ 4096; omega
                                sym =>
                                fsteps_nogrp; ftactic =>
                                  apply vkst_wp_load64 (hLiftRo hSbRo.2.2.2.1)
                                fsteps_nogrp
                                · ftactic =>
                                    rw [Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hSbRo.1.2.2.1,
                                      Nat.mod_eq_of_lt hMulB,
                                      show (4096 : BitVec 64).toNat = 4096 from rfl] at hc
                                    exact hFail3.val fun h => by
                                      have := (h.2.2.2.2.2.2.2.2 _ hMemPt).2.2.2.2.1
                                      change _ ≤ 4096 at this; omega
                                · ftactic =>
                                  have hqsB :
                                      (pts[k.toNat]'(by omega)).q * sb.frameScale ≤ vkstMaxQS := by
                                    rw [Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hSbRo.1.2.2.1,
                                      Nat.mod_eq_of_lt hMulB,
                                      show (4096 : BitVec 64).toNat = 4096 from rfl] at hc
                                    change _ ≤ 4096; omega
                                  sym =>
                                  fsteps_nogrp; ftactic =>
                                    apply vkst_wp_load64 (hLiftRo (by rw [hIdx]; exact lpx))
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hFail3.val fun h =>
                                        (vkst_scaled_shift_iff hpx hq2).mp hc
                                          (h.2.2.2.2.2.2.2.2 _ hMemPt).1.2.2.2.2.1
                                  · ftactic =>
                                    have hxB : vkstInScaledQ (pts[k.toNat]'(by omega)).q
                                        (pts[k.toNat]'(by omega)).xQ :=
                                      Classical.byContradiction
                                        (mt (vkst_scaled_shift_iff hpx hq2).mpr hc)
                                    sym =>
                                    fsteps_nogrp; ftactic =>
                                      apply vkst_wp_load64 (hLiftRo (by rw [hIdx]; exact lpy))
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hFail3.val fun h =>
                                          (vkst_scaled_shift_iff hpy hq2).mp hc
                                            (h.2.2.2.2.2.2.2.2 _ hMemPt).1.2.2.2.2.2.1
                                    · ftactic =>
                                      have hyB : vkstInScaledQ (pts[k.toNat]'(by omega)).q
                                          (pts[k.toNat]'(by omega)).yQ :=
                                        Classical.byContradiction
                                          (mt (vkst_scaled_shift_iff hpy hq2).mpr hc)
                                      sym =>
                                      fsteps_nogrp; ftactic =>
                                        apply vkst_wp_load64 (hLiftRo (by rw [hIdx]; exact lpz))
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact hFail3.val fun h =>
                                            (vkst_scaled_shift_iff hpz hq2).mp hc
                                              (h.2.2.2.2.2.2.2.2 _ hMemPt).1.2.2.2.2.2.2
                                      · ftactic =>
                                        have hzB : vkstInScaledQ (pts[k.toNat]'(by omega)).q
                                            (pts[k.toNat]'(by omega)).zQ :=
                                          Classical.byContradiction
                                            (mt (vkst_scaled_shift_iff hpz hq2).mpr hc)
                                        have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                                          vkst_bv64_add1_toNat (by omega)
                                        refine ⟨⟨rfl, by rw [hk1]; omega, fun i hi => ?_⟩,
                                          by rw [hk1]; omega⟩
                                        rw [hk1] at hi
                                        by_cases hlt : i < k.toNat
                                        · exact hkOk i hlt
                                        · have heq : i = k.toNat := by omega
                                          subst heq
                                          exact ⟨⟨hSaV, hq1, hq2, hqsA, hxB, hyB, hzB⟩,
                                            ⟨hSbV, hq1, hq2, hqsB, hxB, hyB, hzB⟩⟩
                          · ftactic =>
                            rw [Nat.mod_eq_of_lt hnPts64] at hc
                            have hAllPt : ∀ pt ∈ pts,
                                VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt := by
                              intro pt hmem; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
                              exact hkOk i (by omega)
                            have hInV : inputsValid :=
                              ⟨hPtsNe, hNP1, hNP2, hNPlLe, hPlNeOfPos, hSaV, hSbV, hAllPl, hAllPt⟩
                            have hPost := hHold.val.elim (fun h => absurd hInV h.1) (fun h => h.2)
                            have hPostH : VkstHold (
                              let (rc, evts) := vkstDetectSplitEval sa sb pts planes outCap
                              if rc = vkstOk then
                                ∀ m', (VkstSplitEvtArrayAt pSplits evts ⋆
                                  VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * evts.length))
                                    (outCap - evts.length) ⋆ VkstSplitOutAt pInfo evts.length ⋆
                                    R) m' → Q (1#64, ()) m'
                              else
                                ∀ m', (VkstSplitEvtSlots pSplits outCap ⋆
                                  VkstWord64Slots pInfo 40 ⋆ R) m' →
                                  Q (BitVec.ofNat 64 rc, ()) m') := ⟨hPost⟩
                            clear hHold hFail3 hPost
                            have hInfoTanNe : pInfo + 16#64 ≠ 0#64 := fun h0 => by
                              have := congrArg BitVec.toNat h0
                              rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
                                Nat.mod_eq_of_lt (by omega),
                                show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
                            have hInfoTanNw : (pInfo + 16#64).toNat + 304 < 2 ^ 64 := by
                              rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
                                Nat.mod_eq_of_lt (by omega)]; omega
                            sym =>
                            fsteps_nogrp; ftactic => apply vkst_wp_load64 (hLiftRo lCap)
                            fsteps_nogrp; ftactic =>
                              with_reducible exact (vkst_detect_split_loop3_wp hTan hSaNe hSbNe
                                hPtsNe hInfoTanNe hInfoTanNw hnPts64 hnPl64 hCap64 hNP2 hNPlLe
                                hPtsNw hPtsLen hPtsRo hPlLen hPlRo hSaRo hSbRo hRmR hAllPl hAllPt
                                hMem hPostH)

#assert_std3 vkst_detect_branch_and_split_wp

end LeanQbe.T.Examples.BRep.Proofs
