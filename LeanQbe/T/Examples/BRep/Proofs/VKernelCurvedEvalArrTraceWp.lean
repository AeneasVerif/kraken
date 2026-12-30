/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalSegsWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalArrLinkWp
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
# FrameCalc V2.10 Layer 1 Arrangement Slot, Scratch, & Loop-Trace WP Helpers (100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalArrTraceWp.lean`)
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

/-! ## 1. Reusable Separation-Logic Buffer Split/Join, Append, & Collapse Helpers -/

private structure VkceArr2Hold (P : Prop) : Prop where
  val : P

private theorem vkce_stride_add (base : BitVec 64) (s a b : Nat) :
    base + BitVec.ofNat 64 (s * a) + BitVec.ofNat 64 (s * b) =
      base + BitVec.ofNat 64 (s * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1
  rw [← BitVec.ofNat_add (n := 64)]; congr 1; rw [Nat.mul_add]

private theorem vkce_stride_succ (base : BitVec 64) (s k : Nat) :
    base + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * k) =
      base + BitVec.ofNat 64 (s * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  rw [← BitVec.ofNat_add (n := 64)]; congr 1
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

public theorem vkce_word64Slots_split {base : BitVec 64} {n cap : Nat} {m : Mem 64}
    (hle : n ≤ cap) (h : VkceWord64Slots base cap m) :
    (VkceWord64Slots base n ⋆ VkceWord64Slots (base + BitVec.ofNat 64 (8 * n)) (cap - n)) m := by
  induction n generalizing base cap m with
  | zero =>
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, VkceWord64Slots]
    fperm h
  | succ k ih =>
    cases cap with
    | zero => omega
    | succ c' =>
      obtain ⟨m1, m2, hu, hdj, h0, hrest⟩ := sep_iff.mp h
      have hsp := ih (by omega : k ≤ c') hrest
      rw [vkce_stride_succ base 8 k] at hsp
      have h1 : ((fun mx => ∃ w, cell64 base w mx) ⋆
          (VkceWord64Slots (base + 8#64) k ⋆
            VkceWord64Slots (base + BitVec.ofNat 64 (8 * (k + 1))) (c' - k))) m :=
        sep_iff.mpr ⟨m1, m2, hu, hdj, h0, hsp⟩
      simp only [Nat.succ_sub_succ_eq_sub, VkceWord64Slots]; fperm h1

public theorem vkce_word64Slots_join {base : BitVec 64} {n cap : Nat} {m : Mem 64}
    (hle : n ≤ cap)
    (h : (VkceWord64Slots base n ⋆ VkceWord64Slots (base + BitVec.ofNat 64 (8 * n)) (cap - n)) m) :
    VkceWord64Slots base cap m := by
  induction n generalizing base cap m with
  | zero =>
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, VkceWord64Slots] at h
    fperm h
  | succ k ih =>
    cases cap with
    | zero => omega
    | succ c' =>
      simp only [Nat.succ_sub_succ_eq_sub, VkceWord64Slots] at h ⊢
      have h1 : ((fun mx => ∃ w, cell64 base w mx) ⋆
          (VkceWord64Slots (base + 8#64) k ⋆
            VkceWord64Slots (base + BitVec.ofNat 64 (8 * (k + 1))) (c' - k))) m := by
        fperm h
      obtain ⟨m1, m2, hu, hdj, h0, hrest⟩ := sep_iff.mp h1
      rw [← vkce_stride_succ base 8 k] at hrest
      exact sep_iff.mpr ⟨m1, m2, hu, hdj, h0, ih (by omega) hrest⟩

private theorem vkce_heSlots_split {base : BitVec 64} {n cap : Nat} {m : Mem 64}
    (hle : n ≤ cap) (h : VkceUvHeSlots base cap m) :
    (VkceUvHeSlots base n ⋆ VkceUvHeSlots (base + BitVec.ofNat 64 (64 * n)) (cap - n)) m := by
  induction n generalizing base cap m with
  | zero =>
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, VkceUvHeSlots]
    fperm h
  | succ k ih =>
    cases cap with
    | zero => omega
    | succ c' =>
      obtain ⟨m1, m2, hu, hdj, h0, hrest⟩ := sep_iff.mp h
      have hsp := ih (by omega : k ≤ c') hrest
      rw [vkce_stride_succ base 64 k] at hsp
      have h1 : (VkceWord64Slots base 8 ⋆
          (VkceUvHeSlots (base + 64#64) k ⋆
            VkceUvHeSlots (base + BitVec.ofNat 64 (64 * (k + 1))) (c' - k))) m :=
        sep_iff.mpr ⟨m1, m2, hu, hdj, h0, hsp⟩
      simp only [Nat.succ_sub_succ_eq_sub, VkceUvHeSlots]; fperm h1

public theorem vkce_heSlots_join {base : BitVec 64} {n cap : Nat} {m : Mem 64}
    (hle : n ≤ cap)
    (h : (VkceUvHeSlots base n ⋆ VkceUvHeSlots (base + BitVec.ofNat 64 (64 * n)) (cap - n)) m) :
    VkceUvHeSlots base cap m := by
  induction n generalizing base cap m with
  | zero =>
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, VkceUvHeSlots] at h
    fperm h
  | succ k ih =>
    cases cap with
    | zero => omega
    | succ c' =>
      simp only [Nat.succ_sub_succ_eq_sub, VkceUvHeSlots] at h ⊢
      have h1 : (VkceWord64Slots base 8 ⋆
          (VkceUvHeSlots (base + 64#64) k ⋆
            VkceUvHeSlots (base + BitVec.ofNat 64 (64 * (k + 1))) (c' - k))) m := by
        fperm h
      obtain ⟨m1, m2, hu, hdj, h0, hrest⟩ := sep_iff.mp h1
      rw [← vkce_stride_succ base 64 k] at hrest
      exact sep_iff.mpr ⟨m1, m2, hu, hdj, h0, ih (by omega) hrest⟩

public theorem vkce_ptSlots_join {base : BitVec 64} {n cap : Nat} {m : Mem 64}
    (hle : n ≤ cap)
    (h : (VkceUvPtSlots base n ⋆ VkceUvPtSlots (base + BitVec.ofNat 64 (16 * n)) (cap - n)) m) :
    VkceUvPtSlots base cap m := by
  induction n generalizing base cap m with
  | zero =>
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, VkceUvPtSlots] at h
    fperm h
  | succ k ih =>
    cases cap with
    | zero => omega
    | succ c' =>
      simp only [Nat.succ_sub_succ_eq_sub, VkceUvPtSlots] at h ⊢
      have h1 : (VkceWord64Slots base 2 ⋆
          (VkceUvPtSlots (base + 16#64) k ⋆
            VkceUvPtSlots (base + BitVec.ofNat 64 (16 * (k + 1))) (c' - k))) m := by
        fperm h
      obtain ⟨m1, m2, hu, hdj, h0, hrest⟩ := sep_iff.mp h1
      rw [← vkce_stride_succ base 16 k] at hrest
      exact sep_iff.mpr ⟨m1, m2, hu, hdj, h0, ih (by omega) hrest⟩

private theorem vkce_loopSlots_join {base : BitVec 64} {n cap : Nat} {m : Mem 64}
    (hle : n ≤ cap)
    (h : (VkceUvLoopSlots base n ⋆ VkceUvLoopSlots (base + BitVec.ofNat 64 (48 * n)) (cap - n)) m) :
    VkceUvLoopSlots base cap m := by
  induction n generalizing base cap m with
  | zero =>
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, VkceUvLoopSlots] at h
    fperm h
  | succ k ih =>
    cases cap with
    | zero => omega
    | succ c' =>
      simp only [Nat.succ_sub_succ_eq_sub, VkceUvLoopSlots] at h ⊢
      have h1 : (VkceWord64Slots base 6 ⋆
          (VkceUvLoopSlots (base + 48#64) k ⋆
            VkceUvLoopSlots (base + BitVec.ofNat 64 (48 * (k + 1))) (c' - k))) m := by
        fperm h
      obtain ⟨m1, m2, hu, hdj, h0, hrest⟩ := sep_iff.mp h1
      rw [← vkce_stride_succ base 48 k] at hrest
      exact sep_iff.mpr ⟨m1, m2, hu, hdj, h0, ih (by omega) hrest⟩

public theorem vkce_ptArray_to_slots {base : BitVec 64} {pts : List VkceUvPtModel} {m : Mem 64}
    (h : VkceUvPtArrayAt base pts m) : VkceUvPtSlots base pts.length m := by
  induction pts generalizing base m with
  | nil => exact h
  | cons pt rest ih =>
    obtain ⟨m1, m2, hu, hdj, ⟨_, _, hc⟩, hrest⟩ := sep_iff.mp h
    obtain ⟨ma, mb, hua, hdja, hcu, hcv⟩ := sep_iff.mp hc
    have h2 : VkceWord64Slots base 2 m1 := by
      have hv : VkceWord64Slots (base + 8#64) 1 mb := by
        unfold VkceWord64Slots; unfold VkceWord64Slots
        have h0 : (fun mx => ∃ w, cell64 (base + 8#64) w mx) mb := ⟨BitVec.ofInt 64 pt.v, hcv⟩
        fperm h0
      exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨BitVec.ofInt 64 pt.u, hcu⟩, hv⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, h2, ih hrest⟩

private theorem vkce_loopAt_to_slots {p : BitVec 64} {lp : VkceUvLoopModel} {m : Mem 64}
    (h : VkceUvLoopAt p lp m) : VkceWord64Slots p 6 m := by
  rcases h with ⟨_, _, _, _, hcells⟩
  have h1 : (VkceI128At (p + 16#64) lp.area2 ⋆ (cell64 p (BitVec.ofNat 64 lp.firstHe) ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 lp.nEdges) ⋆
      cell64 (p + 32#64) (BitVec.ofInt 64 lp.areaSgn) ⋆
      cell64 (p + 40#64) (BitVec.ofNat 64 lp.pad))) m := by fperm hcells
  obtain ⟨ma, mb, hu, hdj, ⟨_, _, ha⟩, hb⟩ := sep_iff.mp h1
  have hAddC : ∀ a b : BitVec 64, p + a + b = p + (a + b) := fun a b => BitVec.add_assoc ..
  have hAll : ((cell64 (p + 16#64) (BitVec.ofNat 64 lp.area2.lo) ⋆
      cell64 (p + 24#64) (BitVec.ofInt 64 lp.area2.hi)) ⋆
      (cell64 p (BitVec.ofNat 64 lp.firstHe) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 lp.nEdges) ⋆
       cell64 (p + 32#64) (BitVec.ofInt 64 lp.areaSgn) ⋆
         cell64 (p + 40#64) (BitVec.ofNat 64 lp.pad))) m := by
    rw [hAddC] at ha; exact sep_iff.mpr ⟨ma, mb, hu, hdj, ha, hb⟩
  have hPk : ∀ {q : BitVec 64} {w : BitVec 64} {n : Nat} {mx : Mem 64},
      (cell64 q w ⋆ VkceWord64Slots (q + 8#64) n) mx → VkceWord64Slots q (n + 1) mx := by
    intro q w n mx h0; obtain ⟨m1, m2, hu1, hdj1, hc, hr⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, hu1, hdj1, ⟨w, hc⟩, hr⟩
  have hPack : ∀ {q : BitVec 64} {w : BitVec 64} {n : Nat} {P : Mem 64 → Prop} {mx : Mem 64},
      (cell64 q w ⋆ VkceWord64Slots (q + 8#64) n ⋆ P) mx → (VkceWord64Slots q (n + 1) ⋆ P) mx := by
    intro q w n P mx h0
    have h2 : ((cell64 q w ⋆ VkceWord64Slots (q + 8#64) n) ⋆ P) mx := by fperm h0
    obtain ⟨m1, m2, hu1, hdj1, hL, hP⟩ := sep_iff.mp h2
    exact sep_iff.mpr ⟨m1, m2, hu1, hdj1, hPk hL, hP⟩
  have s0 : (cell64 (p + 40#64) (BitVec.ofNat 64 lp.pad) ⋆ VkceWord64Slots (p + 40#64 + 8#64) 0 ⋆
      (cell64 p (BitVec.ofNat 64 lp.firstHe) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 lp.nEdges) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 lp.area2.lo) ⋆
         cell64 (p + 24#64) (BitVec.ofInt 64 lp.area2.hi) ⋆
       cell64 (p + 32#64) (BitVec.ofInt 64 lp.areaSgn))) m := by unfold VkceWord64Slots; fperm hAll
  have s1 := hPack (fperm% s0 : (cell64 (p + 40#64) _ ⋆ VkceWord64Slots (p + 40#64 + 8#64) 0 ⋆ _) m)
  have s2 := hPack (by rw [hAddC]; fperm s1 : (cell64 (p + 32#64) _ ⋆
    VkceWord64Slots (p + 32#64 + 8#64) 1 ⋆ _) m)
  have s3 := hPack (by rw [hAddC]; fperm s2 : (cell64 (p + 24#64) _ ⋆
    VkceWord64Slots (p + 24#64 + 8#64) 2 ⋆ _) m)
  have s4 := hPack (by rw [hAddC]; fperm s3 : (cell64 (p + 16#64) _ ⋆
    VkceWord64Slots (p + 16#64 + 8#64) 3 ⋆ _) m)
  have s5 := hPack (by rw [hAddC]; fperm s4 : (cell64 (p + 8#64) _ ⋆
    VkceWord64Slots (p + 8#64 + 8#64) 4 ⋆ _) m)
  exact hPk (by fperm s5 : (cell64 p _ ⋆ VkceWord64Slots (p + 8#64) 5) m)

private theorem vkce_loopArray_to_slots {base : BitVec 64} {loops : List VkceUvLoopModel} {m : Mem
  64}
    (h : VkceUvLoopArrayAt base loops m) : VkceUvLoopSlots base loops.length m := by
  induction loops generalizing base m with
  | nil => exact h
  | cons lp rest ih =>
    obtain ⟨m1, m2, hu, hdj, hlp, hrest⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkce_loopAt_to_slots hlp, ih hrest⟩

private theorem vkce_ptArray_append {base : BitVec 64} {pts : List VkceUvPtModel} {pt :
  VkceUvPtModel}
    {m : Mem 64} (h : (VkceUvPtArrayAt base pts ⋆
      VkceUvPtAt (base + BitVec.ofNat 64 (16 * pts.length)) pt) m) :
    VkceUvPtArrayAt base (pts ++ [pt]) m := by
  induction pts generalizing base m with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.nil_append, VkceUvPtArrayAt] at h ⊢
    fperm h
  | cons p0 rest ih =>
    simp only [List.length_cons, List.cons_append, VkceUvPtArrayAt] at h ⊢
    have h1 : (VkceUvPtAt base p0 ⋆ (VkceUvPtArrayAt (base + 16#64) rest ⋆
        VkceUvPtAt (base + BitVec.ofNat 64 (16 * (rest.length + 1))) pt)) m := by fperm h
    obtain ⟨m1, m2, hu, hdj, hp0, hrest⟩ := sep_iff.mp h1
    rw [← vkce_stride_succ base 16 rest.length] at hrest
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, hp0, ih hrest⟩

public theorem vkce_ptArray_load {base : BitVec 64} {pts : List VkceUvPtModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (VkceUvPtArrayAt base pts ⋆ R) m) {k : Nat} (hk : k < pts.length) :
    vkceInI64 pts[k].u ∧ vkceInI64 pts[k].v ∧
    loadVal m i64 (base + BitVec.ofNat 64 (16 * k)) = some (BitVec.ofInt 64 pts[k].u) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (16 * k) + 8#64) = some (BitVec.ofInt 64 pts[k].v) := by
  induction pts generalizing base k R m with
  | nil => simp at hk
  | cons pt rest ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      have h1 : (VkceUvPtAt base pt ⋆ (VkceUvPtArrayAt (base + 16#64) rest ⋆ R)) m := by
        unfold VkceUvPtArrayAt at h; fperm h
      obtain ⟨m1, m2, hu, hdj, ⟨huR, hvR, hc⟩, hF⟩ := sep_iff.mp h1
      have hAll : ((cell64 base (BitVec.ofInt 64 pt.u) ⋆
        cell64 (base + 8#64) (BitVec.ofInt 64 pt.v)) ⋆
          (VkceUvPtArrayAt (base + 16#64) rest ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hc, hF⟩
      exact ⟨huR, hvR, loadVal_cell64 (fperm% hAll : (cell64 base _ ⋆ _) m),
        loadVal_cell64 (fperm% hAll : (cell64 (base + 8#64) _ ⋆ _) m)⟩
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have h' : (VkceUvPtArrayAt (base + 16#64) rest ⋆ (VkceUvPtAt base pt ⋆ R)) m := by
        unfold VkceUvPtArrayAt at h; fperm h
      have res := ih h' hk'
      rw [vkce_stride_succ base 16 k'] at res; simpa using res

private theorem vkce_heArray_append {base : BitVec 64} {hes : List VkceUvHeModel} {he :
  VkceUvHeModel}
    {m : Mem 64} (h : (VkceUvHeArrayAt base hes ⋆
      VkceUvHeAt (base + BitVec.ofNat 64 (64 * hes.length)) he) m) :
    VkceUvHeArrayAt base (hes ++ [he]) m := by
  induction hes generalizing base m with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.nil_append, VkceUvHeArrayAt] at h ⊢
    fperm h
  | cons h0 rest ih =>
    simp only [List.length_cons, List.cons_append, VkceUvHeArrayAt] at h ⊢
    have h1 : (VkceUvHeAt base h0 ⋆ (VkceUvHeArrayAt (base + 64#64) rest ⋆
        VkceUvHeAt (base + BitVec.ofNat 64 (64 * (rest.length + 1))) he)) m := by fperm h
    obtain ⟨m1, m2, hu, hdj, hh0, hrest⟩ := sep_iff.mp h1
    rw [← vkce_stride_succ base 64 rest.length] at hrest
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, hh0, ih hrest⟩

private theorem vkce_loopArray_append {base : BitVec 64} {loops : List VkceUvLoopModel}
    {lp : VkceUvLoopModel} {m : Mem 64}
    (h : (VkceUvLoopArrayAt base loops ⋆
      VkceUvLoopAt (base + BitVec.ofNat 64 (48 * loops.length)) lp) m) :
    VkceUvLoopArrayAt base (loops ++ [lp]) m := by
  induction loops generalizing base m with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.nil_append, VkceUvLoopArrayAt] at h ⊢
    fperm h
  | cons l0 rest ih =>
    simp only [List.length_cons, List.cons_append, VkceUvLoopArrayAt] at h ⊢
    have h1 : (VkceUvLoopAt base l0 ⋆ (VkceUvLoopArrayAt (base + 48#64) rest ⋆
        VkceUvLoopAt (base + BitVec.ofNat 64 (48 * (rest.length + 1))) lp)) m := by fperm h
    obtain ⟨m1, m2, hu, hdj, hl0, hrest⟩ := sep_iff.mp h1
    rw [← vkce_stride_succ base 48 rest.length] at hrest
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, hl0, ih hrest⟩

/-! ## 2. Pure Reference Equivalence Lemmas (`vkceFindVert`, `vkceBuildInitHes`,
  `vkceTraceAllLoops`) -/

private theorem vkce_findVert_go_shift (k : Nat) (verts : List VkceUvPtModel) (pt : VkceUvPtModel) :
    vkceFindVert.go pt k verts = (vkceFindVert.go pt 0 verts).map (· + k) := by
  induction verts generalizing k with
  | nil => rfl
  | cons v vs ih =>
    unfold vkceFindVert.go
    split
    · simp
    · rw [ih (k + 1), ih 1, Option.map_map]
      congr 1; funext x; dsimp only [Function.comp_def]; omega

private theorem vkce_findVert_take_succ (verts : List VkceUvPtModel) (pt : VkceUvPtModel)
    {f : Nat} (hf : f < verts.length) (hNone : vkceFindVert (verts.take f) pt = none) :
    vkceFindVert (verts.take (f + 1)) pt =
      if verts[f] == pt then some f else none := by
  unfold vkceFindVert at hNone ⊢
  induction verts generalizing f with
  | nil => simp at hf
  | cons v vs ih =>
    cases f with
    | zero =>
      simp [vkceFindVert.go]
    | succ f' =>
      simp only [List.take_succ_cons, vkceFindVert.go] at hNone ⊢
      split at hNone
      · cases hNone
      · rename_i hNe
        rw [ite_eq_right hNe]
        rw [vkce_findVert_go_shift 1] at hNone ⊢
        have hN0 : vkceFindVert.go pt 0 (vs.take f') = none := by
          cases h : vkceFindVert.go pt 0 (vs.take f')
          · rfl
          · rw [h] at hNone; cases hNone
        have hRec := ih (by simpa using hf) hN0
        rw [hRec]
        simp only [List.getElem_cons_succ]
        split <;> rfl

public theorem vkce_findVert_of_all_ne (verts : List VkceUvPtModel) (pt : VkceUvPtModel)
    (hAll : ∀ f, (hf : f < verts.length) → verts[f] ≠ pt) :
    vkceFindVert verts pt = none := by
  have h : ∀ k, k ≤ verts.length → vkceFindVert (verts.take k) pt = none := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k' ih =>
      rw [vkce_findVert_take_succ verts pt (by omega) (ih (by omega))]
      have hne := hAll k' (by omega)
      simp [hne]
  simpa [List.take_length] using h verts.length (Nat.le_refl _)

public theorem vkce_findVert_of_first_eq (verts : List VkceUvPtModel) (pt : VkceUvPtModel)
    {f : Nat} (hf : f < verts.length) (hEq : verts[f] = pt)
    (hPrev : ∀ j, (hj : j < f) → verts[j]'(by omega) ≠ pt) :
    vkceFindVert verts pt = some f := by
  have hPfx : vkceFindVert (verts.take f) pt = none :=
    vkce_findVert_of_all_ne (verts.take f) pt (fun j hj => by
      rw [List.getElem_take]; exact hPrev j (by simp [List.length_take] at hj; omega))
  have hSucc := vkce_findVert_take_succ verts pt hf hPfx
  simp only [hEq, beq_self_eq_true, ↓reduceIte] at hSucc
  have hApp : ∀ (l1 l2 : List VkceUvPtModel) (idx : Nat),
      vkceFindVert l1 pt = some idx → vkceFindVert (l1 ++ l2) pt = some idx := by
    intro l1 l2 idx h1
    unfold vkceFindVert at h1 ⊢
    induction l1 generalizing idx with
    | nil => cases h1
    | cons v vs ih =>
      simp only [List.cons_append, vkceFindVert.go] at h1 ⊢
      split at h1
      · rename_i hc; rw [ite_eq_left hc]; exact h1
      · rename_i hc; rw [ite_eq_right hc]
        rw [vkce_findVert_go_shift 1] at h1 ⊢
        cases hv : vkceFindVert.go pt 0 vs with
        | none => rw [hv] at h1; cases h1
        | some r =>
          rw [hv] at h1; simp only [Option.map_some, Option.some.injEq] at h1
          rw [ih r hv, Option.map_some, h1]
  have hSp := (List.take_append_drop (f + 1) verts).symm
  rw [hSp]; exact hApp _ _ _ hSucc

private theorem vkce_linkStar_go_bounds (ord : List Nat) (deg fuel k : Nat)
    (hes : List VkceUvHeModel) (segsLen nVerts : Nat)
    (hOrdPos : 0 < ord.length)
    (hOrdLt : ∀ idx, idx < ord.length → ord.getD idx 0 < hes.length)
    (hBas : ∀ h, (hh : h < hes.length) →
      hes[h].v0 < nVerts ∧ hes[h].v1 < nVerts ∧ hes[h].twin < hes.length ∧
      hes[h].next < hes.length ∧ hes[h].prev < hes.length ∧
      hes[h].segId < segsLen ∧ hes[h].dirSense ≤ 1)
    (hDeg : deg = ord.length) :
    let res := vkceLinkStar.go ord deg fuel k hes
    res.length = hes.length ∧
    ∀ h, (hh : h < res.length) →
      res[h].v0 < nVerts ∧ res[h].v1 < nVerts ∧ res[h].twin < res.length ∧
      res[h].next < res.length ∧ res[h].prev < res.length ∧
      res[h].segId < segsLen ∧ res[h].dirSense ≤ 1 := by
  induction fuel generalizing k hes with
  | zero => exact ⟨rfl, hBas⟩
  | succ f ih =>
    unfold vkceLinkStar.go; dsimp only
    have h0 : ∀ idx, ord.getD idx 0 < hes.length := fun idx => by
      by_cases hi : idx < ord.length
      · exact hOrdLt idx hi
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ord.length ≤ idx)]
        have := hOrdLt 0 hOrdPos; omega
    have hCurLt : ord.getD k 0 < hes.length := h0 k
    have hCwLt : ord.getD (if k = 0 then deg - 1 else k - 1) 0 < hes.length := h0 _
    have hInLt : (hes.getD (ord.getD k 0) default).twin < hes.length := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCurLt, Option.getD_some]
      exact (hBas _ hCurLt).2.2.1
    let eCw := ord.getD (if k = 0 then deg - 1 else k - 1) 0
    let inH := (hes.getD (ord.getD k 0) default).twin
    let hes1 := hes.set inH { hes.getD inH default with next := eCw }
    let hes2 := hes1.set eCw { hes1.getD eCw default with prev := inH }
    have hL1 : hes1.length = hes.length := List.length_set ..
    have hL2 : hes2.length = hes.length := by simp [hes2, hL1]
    have hBas1 : ∀ h, (hh : h < hes1.length) →
        hes1[h].v0 < nVerts ∧ hes1[h].v1 < nVerts ∧ hes1[h].twin < hes1.length ∧
        hes1[h].next < hes1.length ∧ hes1[h].prev < hes1.length ∧
        hes1[h].segId < segsLen ∧ hes1[h].dirSense ≤ 1 := fun h hh => by
      have hh' : h < hes.length := by rwa [hL1] at hh
      rw [hL1]
      by_cases heq : h = inH
      · subst heq
        have hGdIn : hes.getD inH default = hes[inH]'hInLt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hInLt, Option.getD_some]
        dsimp only [hes1]
        rw [List.getElem_set_self, hGdIn]
        have hb := hBas inH hInLt
        exact ⟨hb.1, hb.2.1, hb.2.2.1, hCwLt, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
      · simp only [hes1, List.getElem_set_ne (Ne.symm heq)]; exact hBas h hh'
    have hBas2 : ∀ h, (hh : h < hes2.length) →
        hes2[h].v0 < nVerts ∧ hes2[h].v1 < nVerts ∧ hes2[h].twin < hes2.length ∧
        hes2[h].next < hes2.length ∧ hes2[h].prev < hes2.length ∧
        hes2[h].segId < segsLen ∧ hes2[h].dirSense ≤ 1 := fun h hh => by
      have hh1 : h < hes1.length := by simp [hes2] at hh; exact hh
      have hCwLt1 : eCw < hes1.length := by rw [hL1]; exact hCwLt
      have hInLt1 : inH < hes1.length := by rw [hL1]; exact hInLt
      rw [show hes2.length = hes1.length from List.length_set ..]
      by_cases heq : h = eCw
      · subst heq
        have hGdCw : hes1.getD eCw default = hes1[eCw]'hCwLt1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCwLt1, Option.getD_some]
        dsimp only [hes2]
        rw [List.getElem_set_self, hGdCw]
        have hb := hBas1 eCw hCwLt1
        exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hInLt1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
      · simp only [hes2, List.getElem_set_ne (Ne.symm heq)]; exact hBas1 h hh1
    have hRec := ih (k + 1) hes2 (fun idx hi => by rw [hL2]; exact hOrdLt idx hi) hBas2
    exact ⟨by rw [hRec.1, hL2], hRec.2⟩

private theorem vkce_insertAngle_mem {segs : List VkceUvSegModel} {hes : List VkceUvHeModel}
    {keyH : Nat} {acc res : List Nat} (hEq : vkceInsertAngle segs hes keyH acc = some res)
    {x : Nat} (hx : x ∈ res) : x = keyH ∨ x ∈ acc := by
  induction acc generalizing res with
  | nil =>
    simp only [vkceInsertAngle, Option.some.injEq] at hEq
    subst hEq; simp at hx; exact Or.inl hx
  | cons hd tl ih =>
    unfold vkceInsertAngle at hEq; dsimp only at hEq
    split at hEq
    · cases hEq
    · split at hEq
      · cases hRec : vkceInsertAngle segs hes keyH tl with
        | none => rw [hRec] at hEq; cases hEq
        | some rest =>
          rw [hRec] at hEq; simp only [Option.some.injEq] at hEq; subst hEq
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact Or.inr (List.mem_cons_self ..)
          · rcases ih hRec hx' with rfl | hm
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ hm)
      · simp only [Option.some.injEq] at hEq; subst hEq
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons.mpr h2)

private theorem vkce_sortVertexStar_lt {segs : List VkceUvSegModel} {hes : List VkceUvHeModel}
    {v : Nat} {ord : List Nat} (hEq : vkceSortVertexStar segs hes v = some ord)
    {idx : Nat} (hi : idx < ord.length) : ord.getD idx 0 < hes.length := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hMem := List.getElem_mem hi
  unfold vkceSortVertexStar at hEq
  have hFold : ∀ (xs acc res : List Nat),
      xs.foldlM (fun a h => vkceInsertAngle segs hes h a) acc = some res →
      (∀ y ∈ xs, y < hes.length) → (∀ y ∈ acc, y < hes.length) →
      ∀ y ∈ res, y < hes.length := by
    intro xs; induction xs with
    | nil => intro acc res hF _ hA y hy; simp at hF; subst hF; exact hA y hy
    | cons x rest ih =>
      intro acc res hF hXs hA y hy
      simp only [List.foldlM_cons] at hF
      cases hIns : vkceInsertAngle segs hes x acc with
      | none => rw [hIns] at hF; cases hF
      | some acc1 =>
        rw [hIns] at hF
        exact ih acc1 res hF (fun z hz => hXs z (List.mem_cons_of_mem _ hz))
          (fun z hz => by
            rcases vkce_insertAngle_mem hIns hz with rfl | hIn
            · exact hXs z (List.mem_cons_self ..)
            · exact hA z hIn) y hy
  exact hFold _ [] ord hEq
    (fun y hy => List.mem_range.mp (List.mem_filter.mp hy).1) (fun _ h => by cases h) _ hMem

public theorem vkce_linkAllVerts_preserves_bounds {segs : List VkceUvSegModel}
    {hes0 hes1 : List VkceUvHeModel} {nVerts : Nat}
    (hEq : vkceLinkAllVerts segs hes0 nVerts = some hes1)
    (hBas0 : ∀ h, (hh : h < hes0.length) →
      hes0[h].v0 < nVerts ∧ hes0[h].v1 < nVerts ∧ hes0[h].twin < hes0.length ∧
      hes0[h].next < hes0.length ∧ hes0[h].prev < hes0.length ∧
      hes0[h].segId < segs.length ∧ hes0[h].dirSense ≤ 1) :
    hes1.length = hes0.length ∧
    ∀ h, (hh : h < hes1.length) →
      hes1[h].v0 < nVerts ∧ hes1[h].v1 < nVerts ∧ hes1[h].twin < hes1.length ∧
      hes1[h].next < hes1.length ∧ hes1[h].prev < hes1.length ∧
      hes1[h].segId < segs.length ∧ hes1[h].dirSense ≤ 1 := by
  unfold vkceLinkAllVerts at hEq
  suffices ∀ fuel v hes,
      vkceLinkAllVerts.go segs fuel v hes = some hes1 →
      (∀ h, (hh : h < hes.length) →
        hes[h].v0 < nVerts ∧ hes[h].v1 < nVerts ∧ hes[h].twin < hes.length ∧
        hes[h].next < hes.length ∧ hes[h].prev < hes.length ∧
        hes[h].segId < segs.length ∧ hes[h].dirSense ≤ 1) →
      hes1.length = hes.length ∧
      ∀ h, (hh : h < hes1.length) →
        hes1[h].v0 < nVerts ∧ hes1[h].v1 < nVerts ∧ hes1[h].twin < hes1.length ∧
        hes1[h].next < hes1.length ∧ hes1[h].prev < hes1.length ∧
        hes1[h].segId < segs.length ∧ hes1[h].dirSense ≤ 1 from
    this nVerts 0 hes0 hEq hBas0
  intro fuel
  induction fuel with
  | zero => intro v hes h hB; simp [vkceLinkAllVerts.go] at h; subst h; exact ⟨rfl, hB⟩
  | succ f ih =>
    intro v hes h hB
    unfold vkceLinkAllVerts.go at h
    cases hS : vkceSortVertexStar segs hes v with
    | none => rw [hS] at h; cases h
    | some ord =>
      rw [hS] at h
      have hSt : (vkceLinkStar hes ord).length = hes.length ∧
          ∀ k, (hk : k < (vkceLinkStar hes ord).length) →
            (vkceLinkStar hes ord)[k].v0 < nVerts ∧ (vkceLinkStar hes ord)[k].v1 < nVerts ∧
            (vkceLinkStar hes ord)[k].twin < (vkceLinkStar hes ord).length ∧
            (vkceLinkStar hes ord)[k].next < (vkceLinkStar hes ord).length ∧
            (vkceLinkStar hes ord)[k].prev < (vkceLinkStar hes ord).length ∧
            (vkceLinkStar hes ord)[k].segId < segs.length ∧
            (vkceLinkStar hes ord)[k].dirSense ≤ 1 := by
        cases hOrd : ord with
        | nil => exact ⟨rfl, hB⟩
        | cons _ _ =>
          have hOrdLt : ∀ idx, idx < ord.length → ord.getD idx 0 < hes.length :=
            fun idx hi => vkce_sortVertexStar_lt hS hi
          have hGo := vkce_linkStar_go_bounds ord ord.length ord.length 0 hes segs.length nVerts
            (by rw [hOrd]; exact Nat.succ_pos _) hOrdLt hB rfl
          simpa [vkceLinkStar, hOrd] using hGo
      have hRec := ih (v + 1) (vkceLinkStar hes ord) h hSt.2
      exact ⟨by rw [hRec.1, hSt.1], hRec.2⟩

private theorem vkce_area2_contrib_mul128 {ua va ub vb : Int}
    (hua : vkceInUv ua) (hva : vkceInUv va) (hub : vkceInUv ub) (hvb : vkceInUv vb) :
    let dneg := ua - ub
    let vsum := va + vb
    let dnegB := BitVec.ofInt 64 ua - BitVec.ofInt 64 ub
    let vsumB := BitVec.ofInt 64 va + BitVec.ofInt 64 vb
    let loB := dnegB * vsumB
    let hiI := vkceMul128Hi dnegB.toInt vsumB.toInt
    (-(2 ^ 60 : Int) ≤ dneg * vsum) ∧ dneg * vsum ≤ 2 ^ 60 ∧
    (BitVec.ofInt 64 hiI).toInt * (2 ^ 64 : Int) + (loB.toNat : Int) = dneg * vsum := by
  unfold vkceInUv vkceUvBound at hua hva hub hvb
  have hdB : -(2 ^ 29 : Int) ≤ ua - ub ∧ ua - ub ≤ 2 ^ 29 := by omega
  have hvB : -(2 ^ 29 : Int) ≤ va + vb ∧ va + vb ≤ 2 ^ 29 := by omega
  have hProd : -(2 ^ 58 : Int) ≤ (ua - ub) * (va + vb) ∧ (ua - ub) * (va + vb) ≤ 2 ^ 58 := by
    have h1 : 0 ≤ (2 ^ 29 - (ua - ub)) * (2 ^ 29 - (va + vb)) :=
      Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (2 ^ 29 + (ua - ub)) * (2 ^ 29 + (va + vb)) :=
      Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ (2 ^ 29 - (ua - ub)) * (2 ^ 29 + (va + vb)) :=
      Int.mul_nonneg (by omega) (by omega)
    have h4 : 0 ≤ (2 ^ 29 + (ua - ub)) * (2 ^ 29 - (va + vb)) :=
      Int.mul_nonneg (by omega) (by omega)
    have e1 : (2 ^ 29 - (ua - ub)) * (2 ^ 29 - (va + vb)) + (2 ^ 29 + (ua - ub)) * (2 ^ 29 + (va +
      vb)) =
        2 * (2 ^ 58 + (ua - ub) * (va + vb)) := by grind
    have e2 : (2 ^ 29 - (ua - ub)) * (2 ^ 29 + (va + vb)) + (2 ^ 29 + (ua - ub)) * (2 ^ 29 - (va +
      vb)) =
        2 * (2 ^ 58 - (ua - ub) * (va + vb)) := by grind
    omega
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  have hdu := vkce_bv64_ofInt_toInt (⟨by omega, by omega⟩ : vkceInI64 (ua - ub))
  have hdv := vkce_bv64_ofInt_toInt (⟨by omega, by omega⟩ : vkceInI64 (va + vb))
  rw [vkce_bv64_ofInt_sub, vkce_bv64_ofInt_add, vkce_bv64_ofInt_mul, hdu, hdv]
  unfold vkceMul128Hi
  let p : Int := (ua - ub) * (va + vb)
  change (BitVec.ofInt 64 (p.ediv (2 ^ 64 : Int))).toInt * (2 ^ 64 : Int) +
    ((BitVec.ofInt 64 p).toNat : Int) = p
  have hDiv : (2 ^ 64 : Int) * (p.ediv (2 ^ 64 : Int)) + p % (2 ^ 64 : Int) = p :=
    Int.mul_ediv_add_emod p (2 ^ 64 : Int)
  have hHiRg : -(2 ^ 63 : Int) ≤ p.ediv (2 ^ 64 : Int) ∧ p.ediv (2 ^ 64 : Int) < 2 ^ 63 := by
    have hModLo : 0 ≤ p % (2 ^ 64 : Int) := Int.emod_nonneg p (by decide)
    have hModHi : p % (2 ^ 64 : Int) < (2 ^ 64 : Int) := Int.emod_lt_of_pos p (by decide)
    omega
  rw [vkce_bv64_ofInt_toInt hHiRg, BitVec.toNat_ofInt]
  have hModNn : 0 ≤ p % (2 ^ 64 : Int) := Int.emod_nonneg p (by decide)
  have hToNat : ((p % ((2 ^ 64 : Nat) : Int)).toNat : Int) = p % (2 ^ 64 : Int) :=
    Int.toNat_of_nonneg hModNn
  rw [hToNat]; omega


/-! ## 3. Separation-Logic Unpack/Pack & Loop Helpers for Fn `11` -/

public theorem vkce_arr_seg_frame {P : Mem 64 → Prop} {m mR : Mem 64} {pSegs : BitVec 64}
    {segs : List VkceUvSegModel} (hSep : (P ⋆ Eq mR) m) (hS : VkceUvSegRoArrayAt pSegs segs mR) :
    VkceUvSegRoArrayAt pSegs segs m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hSep
  intro k hk
  rcases hS k hk with ⟨r0, r1, r2, r3, r4, r5, l0, l1, l2, l3, l4, l5⟩
  exact ⟨r0, r1, r2, r3, r4, r5,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5⟩

public theorem vkce_arr_desc_frame {P : Mem 64 → Prop} {m mR : Mem 64} {pDesc : BitVec 64}
    {desc : VkceUvArrDescModel} (hSep : (P ⋆ Eq mR) m) (hD : VkceUvArrDescRoAt pDesc desc mR) :
    VkceUvArrDescRoAt pDesc desc m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hSep
  rcases hD with ⟨r0, r1, r2, r3, l0, l1, l2, l3⟩
  exact ⟨r0, r1, r2, r3, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3⟩

private theorem vkce_arr_unpack_word64 {q : BitVec 64} {n : Nat} {P : Mem 64 → Prop} {mx : Mem 64}
    (h : (VkceWord64Slots q (n + 1) ⋆ P) mx) :
    ∃ w, (cell64 q w ⋆ VkceWord64Slots (q + 8#64) n ⋆ P) mx := by
  obtain ⟨ma, mb, hu, hdj, hS, hP⟩ := sep_iff.mp h
  obtain ⟨m1, m2, hu1, hdj1, ⟨w, hw⟩, hR⟩ := sep_iff.mp hS
  have h0 : ((cell64 q w ⋆ VkceWord64Slots (q + 8#64) n) ⋆ P) mx :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, sep_iff.mpr ⟨m1, m2, hu1, hdj1, hw, hR⟩, hP⟩
  exact ⟨w, by fperm h0⟩

private theorem vkce_arr_unpack_word64_8 {q : BitVec 64} {P : Mem 64 → Prop} {mx : Mem 64}
    (h : (VkceWord64Slots q 8 ⋆ P) mx) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7,
      (cell64 q w0 ⋆ cell64 (q + 8#64) w1 ⋆ cell64 (q + 16#64) w2 ⋆ cell64 (q + 24#64) w3 ⋆
       cell64 (q + 32#64) w4 ⋆ cell64 (q + 40#64) w5 ⋆ cell64 (q + 48#64) w6 ⋆
         cell64 (q + 56#64) w7 ⋆ P) mx := by
  have hA : ∀ a b : BitVec 64, q + a + b = q + (a + b) := fun a b => BitVec.add_assoc ..
  obtain ⟨w0, h0⟩ := vkce_arr_unpack_word64 h
  obtain ⟨w1, h1⟩ := vkce_arr_unpack_word64 (fperm% h0 : (VkceWord64Slots (q + 8#64) 7 ⋆ _) mx)
  rw [hA] at h1
  obtain ⟨w2, h2⟩ := vkce_arr_unpack_word64 (fperm% h1 : (VkceWord64Slots (q + 16#64) 6 ⋆ _) mx)
  rw [hA] at h2
  obtain ⟨w3, h3⟩ := vkce_arr_unpack_word64 (fperm% h2 : (VkceWord64Slots (q + 24#64) 5 ⋆ _) mx)
  rw [hA] at h3
  obtain ⟨w4, h4⟩ := vkce_arr_unpack_word64 (fperm% h3 : (VkceWord64Slots (q + 32#64) 4 ⋆ _) mx)
  rw [hA] at h4
  obtain ⟨w5, h5⟩ := vkce_arr_unpack_word64 (fperm% h4 : (VkceWord64Slots (q + 40#64) 3 ⋆ _) mx)
  rw [hA] at h5
  obtain ⟨w6, h6⟩ := vkce_arr_unpack_word64 (fperm% h5 : (VkceWord64Slots (q + 48#64) 2 ⋆ _) mx)
  rw [hA] at h6
  obtain ⟨w7, h7⟩ := vkce_arr_unpack_word64 (fperm% h6 : (VkceWord64Slots (q + 56#64) 1 ⋆ _) mx)
  have hEmp : ∀ {Q : Mem 64 → Prop} {mz : Mem 64}, (VkceWord64Slots (q + 56#64 + 8#64) 0 ⋆ Q) mz →
    Q mz := by
    intro Q mz hz; unfold VkceWord64Slots at hz; fperm hz
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, hEmp (fperm% h7)⟩

private theorem vkce_arr_unpack_word64_6 {q : BitVec 64} {P : Mem 64 → Prop} {mx : Mem 64}
    (h : (VkceWord64Slots q 6 ⋆ P) mx) :
    ∃ w0 w1 w2 w3 w4 w5,
      (cell64 q w0 ⋆ cell64 (q + 8#64) w1 ⋆ cell64 (q + 16#64) w2 ⋆ cell64 (q + 24#64) w3 ⋆
       cell64 (q + 32#64) w4 ⋆ cell64 (q + 40#64) w5 ⋆ P) mx := by
  have hA : ∀ a b : BitVec 64, q + a + b = q + (a + b) := fun a b => BitVec.add_assoc ..
  obtain ⟨w0, h0⟩ := vkce_arr_unpack_word64 h
  obtain ⟨w1, h1⟩ := vkce_arr_unpack_word64 (fperm% h0 : (VkceWord64Slots (q + 8#64) 5 ⋆ _) mx)
  rw [hA] at h1
  obtain ⟨w2, h2⟩ := vkce_arr_unpack_word64 (fperm% h1 : (VkceWord64Slots (q + 16#64) 4 ⋆ _) mx)
  rw [hA] at h2
  obtain ⟨w3, h3⟩ := vkce_arr_unpack_word64 (fperm% h2 : (VkceWord64Slots (q + 24#64) 3 ⋆ _) mx)
  rw [hA] at h3
  obtain ⟨w4, h4⟩ := vkce_arr_unpack_word64 (fperm% h3 : (VkceWord64Slots (q + 32#64) 2 ⋆ _) mx)
  rw [hA] at h4
  obtain ⟨w5, h5⟩ := vkce_arr_unpack_word64 (fperm% h4 : (VkceWord64Slots (q + 40#64) 1 ⋆ _) mx)
  have hEmp : ∀ {Q : Mem 64 → Prop} {mz : Mem 64}, (VkceWord64Slots (q + 40#64 + 8#64) 0 ⋆ Q) mz →
    Q mz := by
    intro Q mz hz; unfold VkceWord64Slots at hz; fperm hz
  exact ⟨w0, w1, w2, w3, w4, w5, hEmp (fperm% h5)⟩

private theorem vkce_arr_unpack_word64_2 {q : BitVec 64} {P : Mem 64 → Prop} {mx : Mem 64}
    (h : (VkceWord64Slots q 2 ⋆ P) mx) :
    ∃ w0 w1, (cell64 q w0 ⋆ cell64 (q + 8#64) w1 ⋆ P) mx := by
  obtain ⟨w0, h0⟩ := vkce_arr_unpack_word64 h
  obtain ⟨w1, h1⟩ := vkce_arr_unpack_word64 (fperm% h0 : (VkceWord64Slots (q + 8#64) 1 ⋆ _) mx)
  have hEmp : ∀ {Q : Mem 64 → Prop} {mz : Mem 64}, (VkceWord64Slots (q + 8#64 + 8#64) 0 ⋆ Q) mz →
    Q mz := by
    intro Q mz hz; unfold VkceWord64Slots at hz; fperm hz
  exact ⟨w0, w1, hEmp (fperm% h1)⟩

public theorem vkce_arr_scr_load {pScr vPtr oPtr visPtr : BitVec 64} {vCap nV nH nL pad : Nat}
    {P : Mem 64 → Prop} {m : Mem 64}
    (h : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆ P) m) :
    vCap < 2 ^ 64 ∧ nV < 2 ^ 64 ∧ nH < 2 ^ 64 ∧ nL < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    loadVal m i64 pScr = some vPtr ∧
    loadVal m i64 (pScr + 8#64) = some (BitVec.ofNat 64 vCap) ∧
    loadVal m i64 (pScr + 16#64) = some oPtr ∧
    loadVal m i64 (pScr + 24#64) = some visPtr := by
  obtain ⟨m1, m2, hu, hdj, ⟨r0, r1, r2, r3, r4, hc⟩, hP⟩ := sep_iff.mp h
  have hAll : ((cell64 pScr vPtr ⋆ cell64 (pScr + 8#64) (BitVec.ofNat 64 vCap) ⋆
    cell64 (pScr + 16#64) oPtr ⋆ cell64 (pScr + 24#64) visPtr ⋆
    cell64 (pScr + 32#64) (BitVec.ofNat 64 nV) ⋆ cell64 (pScr + 40#64) (BitVec.ofNat 64 nH) ⋆
    cell64 (pScr + 48#64) (BitVec.ofNat 64 nL) ⋆ cell64 (pScr + 56#64) (BitVec.ofNat 64 pad)) ⋆
      P) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hc, hP⟩
  exact ⟨r0, r1, r2, r3, r4,
    loadVal_cell64 (fperm% hAll : (cell64 pScr _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (pScr + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (pScr + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (pScr + 24#64) _ ⋆ _) m)⟩

public theorem vkce_arr_scr_store_nv {pScr vPtr oPtr visPtr : BitVec 64} {vCap nV nV' nH nL pad :
  Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (hnV' : nV' < 2 ^ 64)
    (h : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆ P) m) :
    storeOk m i64 (pScr + 32#64) ∧
    (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV' nH nL pad ⋆ P)
      (storeMem m i64 (pScr + 32#64) (BitVec.ofNat 64 nV')) := by
  obtain ⟨m1, m2, hu, hdj, ⟨r0, _, r2, r3, r4, hc⟩, hP⟩ := sep_iff.mp h
  have hAll : ((cell64 pScr vPtr ⋆ cell64 (pScr + 8#64) (BitVec.ofNat 64 vCap) ⋆
    cell64 (pScr + 16#64) oPtr ⋆ cell64 (pScr + 24#64) visPtr ⋆
    cell64 (pScr + 32#64) (BitVec.ofNat 64 nV) ⋆ cell64 (pScr + 40#64) (BitVec.ofNat 64 nH) ⋆
    cell64 (pScr + 48#64) (BitVec.ofNat 64 nL) ⋆ cell64 (pScr + 56#64) (BitVec.ofNat 64 pad)) ⋆
      P) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hc, hP⟩
  obtain ⟨hOk, hSt⟩ := store_cell64 (BitVec.ofNat 64 nV') (fperm% hAll : (cell64 (pScr + 32#64) _ ⋆
    _) m)
  have hSt' : ((cell64 pScr vPtr ⋆ cell64 (pScr + 8#64) (BitVec.ofNat 64 vCap) ⋆
    cell64 (pScr + 16#64) oPtr ⋆ cell64 (pScr + 24#64) visPtr ⋆
    cell64 (pScr + 32#64) (BitVec.ofNat 64 nV') ⋆ cell64 (pScr + 40#64) (BitVec.ofNat 64 nH) ⋆
    cell64 (pScr + 48#64) (BitVec.ofNat 64 nL) ⋆ cell64 (pScr + 56#64) (BitVec.ofNat 64 pad)) ⋆ P)
    (storeMem m i64 (pScr + 32#64) (BitVec.ofNat 64 nV')) := by fperm hSt
  obtain ⟨ma, mb, hua, hdja, hca, hPa⟩ := sep_iff.mp hSt'
  exact ⟨hOk, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨r0, hnV', r2, r3, r4, hca⟩, hPa⟩⟩

public theorem vkce_arr_scr_store_nh {pScr vPtr oPtr visPtr : BitVec 64} {vCap nV nH nH' nL pad :
  Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (hnH' : nH' < 2 ^ 64)
    (h : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆ P) m) :
    storeOk m i64 (pScr + 40#64) ∧
    (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH' nL pad ⋆ P)
      (storeMem m i64 (pScr + 40#64) (BitVec.ofNat 64 nH')) := by
  obtain ⟨m1, m2, hu, hdj, ⟨r0, r1, _, r3, r4, hc⟩, hP⟩ := sep_iff.mp h
  have hAll : ((cell64 pScr vPtr ⋆ cell64 (pScr + 8#64) (BitVec.ofNat 64 vCap) ⋆
    cell64 (pScr + 16#64) oPtr ⋆ cell64 (pScr + 24#64) visPtr ⋆
    cell64 (pScr + 32#64) (BitVec.ofNat 64 nV) ⋆ cell64 (pScr + 40#64) (BitVec.ofNat 64 nH) ⋆
    cell64 (pScr + 48#64) (BitVec.ofNat 64 nL) ⋆ cell64 (pScr + 56#64) (BitVec.ofNat 64 pad)) ⋆
      P) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hc, hP⟩
  obtain ⟨hOk, hSt⟩ := store_cell64 (BitVec.ofNat 64 nH') (fperm% hAll : (cell64 (pScr + 40#64) _ ⋆
    _) m)
  have hSt' : ((cell64 pScr vPtr ⋆ cell64 (pScr + 8#64) (BitVec.ofNat 64 vCap) ⋆
    cell64 (pScr + 16#64) oPtr ⋆ cell64 (pScr + 24#64) visPtr ⋆
    cell64 (pScr + 32#64) (BitVec.ofNat 64 nV) ⋆ cell64 (pScr + 40#64) (BitVec.ofNat 64 nH') ⋆
    cell64 (pScr + 48#64) (BitVec.ofNat 64 nL) ⋆ cell64 (pScr + 56#64) (BitVec.ofNat 64 pad)) ⋆ P)
    (storeMem m i64 (pScr + 40#64) (BitVec.ofNat 64 nH')) := by fperm hSt
  obtain ⟨ma, mb, hua, hdja, hca, hPa⟩ := sep_iff.mp hSt'
  exact ⟨hOk, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨r0, r1, hnH', r3, r4, hca⟩, hPa⟩⟩

private theorem vkce_arr_scr_store_nl {pScr vPtr oPtr visPtr : BitVec 64} {vCap nV nH nL nL' pad :
  Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (hnL' : nL' < 2 ^ 64)
    (h : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆ P) m) :
    storeOk m i64 (pScr + 48#64) ∧
    (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL' pad ⋆ P)
      (storeMem m i64 (pScr + 48#64) (BitVec.ofNat 64 nL')) := by
  obtain ⟨m1, m2, hu, hdj, ⟨r0, r1, r2, _, r4, hc⟩, hP⟩ := sep_iff.mp h
  have hAll : ((cell64 pScr vPtr ⋆ cell64 (pScr + 8#64) (BitVec.ofNat 64 vCap) ⋆
    cell64 (pScr + 16#64) oPtr ⋆ cell64 (pScr + 24#64) visPtr ⋆
    cell64 (pScr + 32#64) (BitVec.ofNat 64 nV) ⋆ cell64 (pScr + 40#64) (BitVec.ofNat 64 nH) ⋆
    cell64 (pScr + 48#64) (BitVec.ofNat 64 nL) ⋆ cell64 (pScr + 56#64) (BitVec.ofNat 64 pad)) ⋆
      P) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hc, hP⟩
  obtain ⟨hOk, hSt⟩ := store_cell64 (BitVec.ofNat 64 nL') (fperm% hAll : (cell64 (pScr + 48#64) _ ⋆
    _) m)
  have hSt' : ((cell64 pScr vPtr ⋆ cell64 (pScr + 8#64) (BitVec.ofNat 64 vCap) ⋆
    cell64 (pScr + 16#64) oPtr ⋆ cell64 (pScr + 24#64) visPtr ⋆
    cell64 (pScr + 32#64) (BitVec.ofNat 64 nV) ⋆ cell64 (pScr + 40#64) (BitVec.ofNat 64 nH) ⋆
    cell64 (pScr + 48#64) (BitVec.ofNat 64 nL') ⋆ cell64 (pScr + 56#64) (BitVec.ofNat 64 pad)) ⋆ P)
    (storeMem m i64 (pScr + 48#64) (BitVec.ofNat 64 nL')) := by fperm hSt
  obtain ⟨ma, mb, hua, hdja, hca, hPa⟩ := sep_iff.mp hSt'
  exact ⟨hOk, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨r0, r1, r2, hnL', r4, hca⟩, hPa⟩⟩

/-- Helper 11a: Write twin half-edge pair `he0, he1` at `out_hes[2*i]` and `out_hes[2*i+1]`. -/
public theorem vkce_arr_write_he_pair_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pHes iBv id0Bv id1Bv : BitVec 64} {hes : List VkceUvHeModel} {rem : Nat}
    {Frame : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [i64]}
    (hiLt : iBv.toNat < 512) (hHesLen : hes.length = 2 * iBv.toNat)
    (hMem : (VkceUvHeArrayAt pHes hes ⋆
      VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * (2 * iBv.toNat))) (rem + 2) ⋆ Frame) m)
    (hCont : ∀ m',
      let h0 := 2 * iBv.toNat; let h1 := h0 + 1
      let he0 : VkceUvHeModel := ⟨id0Bv.toNat, id1Bv.toNat, h1, h0, h0, 0, iBv.toNat, 0⟩
      let he1 : VkceUvHeModel := ⟨id1Bv.toNat, id0Bv.toNat, h0, h1, h1, 0, iBv.toNat, 1⟩
      (VkceUvHeArrayAt pHes (hes ++ [he0, he1]) ⋆
        VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * (2 * iBv.toNat + 2))) rem ⋆ Frame) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var iBv, Arg.imm 2,
        ()) } fun h0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var h0.1, Arg.imm 1,
         ()) } fun h1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h0.1, Arg.imm 64,
         ()) } fun o0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var o0.1,
         ()) } fun a0 =>
       Expr.store (t := i64) (Arg.var id0Bv) (Arg.var a0.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h0.1, Arg.imm 64,
         ()) } fun o1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var o1.1,
         ()) } fun a1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a1.1, Arg.imm 8,
         ()) } fun f1 =>
       Expr.store (t := i64) (Arg.var id1Bv) (Arg.var f1.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h0.1, Arg.imm 64,
         ()) } fun o2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var o2.1,
         ()) } fun a2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a2.1, Arg.imm 16,
         ()) } fun f2 =>
       Expr.store (t := i64) (Arg.var h1.1) (Arg.var f2.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h0.1, Arg.imm 64,
         ()) } fun o3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var o3.1,
         ()) } fun a3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a3.1, Arg.imm 24,
         ()) } fun f3 =>
       Expr.store (t := i64) (Arg.var h0.1) (Arg.var f3.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h0.1, Arg.imm 64,
         ()) } fun o4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var o4.1,
         ()) } fun a4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a4.1, Arg.imm 32,
         ()) } fun f4 =>
       Expr.store (t := i64) (Arg.var h0.1) (Arg.var f4.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h0.1, Arg.imm 64,
         ()) } fun o5 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var o5.1,
         ()) } fun a5 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a5.1, Arg.imm 40,
         ()) } fun f5 =>
       Expr.store (t := i64) (Arg.imm 0) (Arg.var f5.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h0.1, Arg.imm 64,
         ()) } fun o6 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var o6.1,
         ()) } fun a6 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a6.1, Arg.imm 48,
         ()) } fun f6 =>
       Expr.store (t := i64) (Arg.var iBv) (Arg.var f6.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h0.1, Arg.imm 64,
         ()) } fun o7 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var o7.1,
         ()) } fun a7 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a7.1, Arg.imm 56,
         ()) } fun f7 =>
       Expr.store (t := i64) (Arg.imm 0) (Arg.var f7.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h1.1, Arg.imm 64,
         ()) } fun p0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var p0.1,
         ()) } fun b0 =>
       Expr.store (t := i64) (Arg.var id1Bv) (Arg.var b0.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h1.1, Arg.imm 64,
         ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var p1.1,
         ()) } fun b1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b1.1, Arg.imm 8,
         ()) } fun g1 =>
       Expr.store (t := i64) (Arg.var id0Bv) (Arg.var g1.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h1.1, Arg.imm 64,
         ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var p2.1,
         ()) } fun b2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b2.1, Arg.imm 16,
         ()) } fun g2 =>
       Expr.store (t := i64) (Arg.var h0.1) (Arg.var g2.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h1.1, Arg.imm 64,
         ()) } fun p3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var p3.1,
         ()) } fun b3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b3.1, Arg.imm 24,
         ()) } fun g3 =>
       Expr.store (t := i64) (Arg.var h1.1) (Arg.var g3.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h1.1, Arg.imm 64,
         ()) } fun p4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var p4.1,
         ()) } fun b4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b4.1, Arg.imm 32,
         ()) } fun g4 =>
       Expr.store (t := i64) (Arg.var h1.1) (Arg.var g4.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h1.1, Arg.imm 64,
         ()) } fun p5 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var p5.1,
         ()) } fun b5 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b5.1, Arg.imm 40,
         ()) } fun g5 =>
       Expr.store (t := i64) (Arg.imm 0) (Arg.var g5.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h1.1, Arg.imm 64,
         ()) } fun p6 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var p6.1,
         ()) } fun b6 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b6.1, Arg.imm 48,
         ()) } fun g6 =>
       Expr.store (t := i64) (Arg.var iBv) (Arg.var g6.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h1.1, Arg.imm 64,
         ()) } fun p7 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes, Arg.var p7.1,
         ()) } fun b7 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b7.1, Arg.imm 56,
         ()) } fun g7 =>
       Expr.store (t := i64) (Arg.imm 1) (Arg.var g7.1) <|
       cont) m := by
  let h0N := 2 * iBv.toNat; let h1N := h0N + 1
  let h0Bv : BitVec 64 := iBv * 2#64
  let h1Bv : BitVec 64 := h0Bv + 1#64
  have hh0Eq : h0Bv = BitVec.ofNat 64 h0N := by
    apply BitVec.eq_of_toNat_eq; simp [h0Bv, h0N]; omega
  have hh1Eq : h1Bv = BitVec.ofNat 64 h1N := by
    apply BitVec.eq_of_toNat_eq; rw [show h1Bv = h0Bv + 1#64 from rfl, hh0Eq]; simp [h1N]
  have hQ0 : pHes + BitVec.ofNat 64 (64 * h0N) = pHes + h0Bv * 64#64 := by
    rw [hh0Eq, vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
  have hQ1 : pHes + BitVec.ofNat 64 (64 * h0N) + 64#64 = pHes + h1Bv * 64#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add (n := 64), show 64 * h0N + 64 = 64 * h1N by omega,
      hh1Eq, vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
  have hQ2 : pHes + BitVec.ofNat 64 (64 * h0N) + 64#64 + 64#64 =
      pHes + BitVec.ofNat 64 (64 * (h0N + 2)) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add (n := 64), ← BitVec.ofNat_add (n :=
      64),
      show 64 * h0N + (64 + 64) = 64 * (h0N + 2) by omega]
  have hUnp0 : (VkceWord64Slots (pHes + h0Bv * 64#64) 8 ⋆
      VkceWord64Slots (pHes + h1Bv * 64#64) 8 ⋆
      VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * (h0N + 2))) rem ⋆
      VkceUvHeArrayAt pHes hes ⋆ Frame) m := by
    have h1 : (VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * h0N)) (rem + 2) ⋆
        (VkceUvHeArrayAt pHes hes ⋆ Frame)) m := by fperm hMem
    unfold VkceUvHeSlots at h1; unfold VkceUvHeSlots at h1
    rw [hQ2, hQ1, hQ0] at h1; fperm h1
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hA0⟩ :=
    vkce_arr_unpack_word64_8 (fperm% hUnp0 : (VkceWord64Slots (pHes + h0Bv * 64#64) 8 ⋆ _) m)
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hA1⟩ :=
    vkce_arr_unpack_word64_8 (fperm% hA0 : (VkceWord64Slots (pHes + h1Bv * 64#64) 8 ⋆ _) m)
  obtain ⟨o0, s0⟩ := store_cell64 id0Bv (fperm% hA1 : (cell64 (pHes + h0Bv * 64#64) _ ⋆ _) m)
  obtain ⟨o1, s1⟩ := store_cell64 id1Bv (fperm% s0 : (cell64 (pHes + h0Bv * 64#64 + 8#64) _ ⋆ _) _)
  obtain ⟨o2, s2⟩ := store_cell64 h1Bv (fperm% s1 : (cell64 (pHes + h0Bv * 64#64 + 16#64) _ ⋆ _) _)
  obtain ⟨o3, s3⟩ := store_cell64 h0Bv (fperm% s2 : (cell64 (pHes + h0Bv * 64#64 + 24#64) _ ⋆ _) _)
  obtain ⟨o4, s4⟩ := store_cell64 h0Bv (fperm% s3 : (cell64 (pHes + h0Bv * 64#64 + 32#64) _ ⋆ _) _)
  obtain ⟨o5, s5⟩ := store_cell64 0#64 (fperm% s4 : (cell64 (pHes + h0Bv * 64#64 + 40#64) _ ⋆ _) _)
  obtain ⟨o6, s6⟩ := store_cell64 iBv (fperm% s5 : (cell64 (pHes + h0Bv * 64#64 + 48#64) _ ⋆ _) _)
  obtain ⟨o7, s7⟩ := store_cell64 0#64 (fperm% s6 : (cell64 (pHes + h0Bv * 64#64 + 56#64) _ ⋆ _) _)
  obtain ⟨p0, t0⟩ := store_cell64 id1Bv (fperm% s7 : (cell64 (pHes + h1Bv * 64#64) _ ⋆ _) _)
  obtain ⟨p1, t1⟩ := store_cell64 id0Bv (fperm% t0 : (cell64 (pHes + h1Bv * 64#64 + 8#64) _ ⋆ _) _)
  obtain ⟨p2, t2⟩ := store_cell64 h0Bv (fperm% t1 : (cell64 (pHes + h1Bv * 64#64 + 16#64) _ ⋆ _) _)
  obtain ⟨p3, t3⟩ := store_cell64 h1Bv (fperm% t2 : (cell64 (pHes + h1Bv * 64#64 + 24#64) _ ⋆ _) _)
  obtain ⟨p4, t4⟩ := store_cell64 h1Bv (fperm% t3 : (cell64 (pHes + h1Bv * 64#64 + 32#64) _ ⋆ _) _)
  obtain ⟨p5, t5⟩ := store_cell64 0#64 (fperm% t4 : (cell64 (pHes + h1Bv * 64#64 + 40#64) _ ⋆ _) _)
  obtain ⟨p6, t6⟩ := store_cell64 iBv (fperm% t5 : (cell64 (pHes + h1Bv * 64#64 + 48#64) _ ⋆ _) _)
  obtain ⟨p7, t7⟩ := store_cell64 1#64 (fperm% t6 : (cell64 (pHes + h1Bv * 64#64 + 56#64) _ ⋆ _) _)
  let he0 : VkceUvHeModel := ⟨id0Bv.toNat, id1Bv.toNat, h1N, h0N, h0N, 0, iBv.toNat, 0⟩
  let he1 : VkceUvHeModel := ⟨id1Bv.toNat, id0Bv.toNat, h0N, h1N, h1N, 0, iBv.toNat, 1⟩
  have hBv0 : BitVec.ofNat 64 id0Bv.toNat = id0Bv := BitVec.eq_of_toNat_eq (by simp)
  have hBv1 : BitVec.ofNat 64 id1Bv.toNat = id1Bv := BitVec.eq_of_toNat_eq (by simp)
  have hBvi : BitVec.ofNat 64 iBv.toNat = iBv := BitVec.eq_of_toNat_eq (by simp)
  have hPackHe0 : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
      ((cell64 (pHes + h0Bv * 64#64) id0Bv ⋆ cell64 (pHes + h0Bv * 64#64 + 8#64) id1Bv ⋆
        cell64 (pHes + h0Bv * 64#64 + 16#64) h1Bv ⋆ cell64 (pHes + h0Bv * 64#64 + 24#64) h0Bv ⋆
        cell64 (pHes + h0Bv * 64#64 + 32#64) h0Bv ⋆ cell64 (pHes + h0Bv * 64#64 + 40#64) 0#64 ⋆
        cell64 (pHes + h0Bv * 64#64 + 48#64) iBv ⋆ cell64 (pHes + h0Bv * 64#64 + 56#64) 0#64) ⋆
          P) mz →
      (VkceUvHeAt (pHes + BitVec.ofNat 64 (64 * hes.length)) he0 ⋆ P) mz := by
    intro P mz hz; obtain ⟨ma, mb, hu, hdj, hL, hR⟩ := sep_iff.mp hz
    refine sep_iff.mpr ⟨ma, mb, hu, hdj, ?_, hR⟩
    rw [hHesLen, hQ0]
    exact ⟨id0Bv.isLt, id1Bv.isLt, by dsimp only [he0, h1N, h0N]; omega,
      by dsimp only [he0, h0N]; omega, by dsimp only [he0, h0N]; omega,
      by dsimp only [he0]; omega, iBv.isLt, by dsimp only [he0]; omega,
      by simpa [he0, hBv0, hBv1, hBvi, hh0Eq, hh1Eq] using hL⟩
  have hPackHe1 : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
      ((cell64 (pHes + h1Bv * 64#64) id1Bv ⋆ cell64 (pHes + h1Bv * 64#64 + 8#64) id0Bv ⋆
        cell64 (pHes + h1Bv * 64#64 + 16#64) h0Bv ⋆ cell64 (pHes + h1Bv * 64#64 + 24#64) h1Bv ⋆
        cell64 (pHes + h1Bv * 64#64 + 32#64) h1Bv ⋆ cell64 (pHes + h1Bv * 64#64 + 40#64) 0#64 ⋆
        cell64 (pHes + h1Bv * 64#64 + 48#64) iBv ⋆ cell64 (pHes + h1Bv * 64#64 + 56#64) 1#64) ⋆
          P) mz →
      (VkceUvHeAt (pHes + BitVec.ofNat 64 (64 * (hes ++ [he0]).length)) he1 ⋆ P) mz := by
    intro P mz hz; obtain ⟨ma, mb, hu, hdj, hL, hR⟩ := sep_iff.mp hz
    refine sep_iff.mpr ⟨ma, mb, hu, hdj, ?_, hR⟩
    have hL1 : pHes + BitVec.ofNat 64 (64 * (hes ++ [he0]).length) = pHes + h1Bv * 64#64 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hHesLen]
      rw [hh1Eq, vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
    rw [hL1]
    exact ⟨id1Bv.isLt, id0Bv.isLt, by dsimp only [he1, h0N]; omega,
      by dsimp only [he1, h1N, h0N]; omega, by dsimp only [he1, h1N, h0N]; omega,
      by dsimp only [he1]; omega, iBv.isLt, by dsimp only [he1]; omega,
      by simpa [he1, hBv0, hBv1, hBvi, hh0Eq, hh1Eq] using hL⟩
  have hM1 := hPackHe0 (fperm% t7)
  have hM2 := hPackHe1 (fperm% hM1)
  obtain ⟨ma, mb, hua, hdja, hApp0, hRb⟩ := sep_iff.mp (fperm% hM2 :
    ((VkceUvHeArrayAt pHes hes ⋆ VkceUvHeAt (pHes + BitVec.ofNat 64 (64 * hes.length)) he0) ⋆
     (VkceUvHeAt (pHes + BitVec.ofNat 64 (64 * (hes ++ [he0]).length)) he1 ⋆
      VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * (h0N + 2))) rem ⋆ Frame)) _)
  have hApp0' := sep_iff.mpr ⟨ma, mb, hua, hdja, vkce_heArray_append hApp0, hRb⟩
  obtain ⟨mc, md, huc, hdjc, hApp1, hRd⟩ := sep_iff.mp (fperm% hApp0' :
    ((VkceUvHeArrayAt pHes (hes ++ [he0]) ⋆
      VkceUvHeAt (pHes + BitVec.ofNat 64 (64 * (hes ++ [he0]).length)) he1) ⋆
     (VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * (h0N + 2))) rem ⋆ Frame)) _)
  have hFin := sep_iff.mpr ⟨mc, md, huc, hdjc, vkce_heArray_append hApp1, hRd⟩
  rw [List.append_assoc] at hFin
  have hFinWp : wp Γ Q X cont _ := hCont _ (by dsimp only [h0N] at hFin; fperm hFin)
  clear hMem hUnp0 hA0 hA1 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7 hM1 hM2 hApp0 hApp0'
    hApp1 hFin hCont
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o0
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o1
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o2
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o3
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o4
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o5
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o6
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o7
    fsteps_nogrp; ftactic => apply vkce_wp_store64 p0
    fsteps_nogrp; ftactic => apply vkce_wp_store64 p1
    fsteps_nogrp; ftactic => apply vkce_wp_store64 p2
    fsteps_nogrp; ftactic => apply vkce_wp_store64 p3
    fsteps_nogrp; ftactic => apply vkce_wp_store64 p4
    fsteps_nogrp; ftactic => apply vkce_wp_store64 p5
    fsteps_nogrp; ftactic => apply vkce_wp_store64 p6
    fsteps_nogrp; ftactic => apply vkce_wp_store64 p7
    fsteps_nogrp; ftactic => exact hFinWp

/-- Helper 11b0: Exact inner loop + loop-finalization `Expr` for one closed face loop. -/
@[expose] public def vkceArrTraceOneLoopExpr (pSegs pHes pLoops vis h nLoops nHesBv : BitVec 64)
    (Jif : Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Jw => Blocks.cons
      (fun (cur, cnt, ()) =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons
            (fun _ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nLoops,
                Arg.imm 48, ()) } fun ol3 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pLoops,
                Arg.var ol3.1, ()) } fun al3 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var al3.1,
                Arg.imm 8, ()) } fun ane =>
              Expr.store (t := i64) (Arg.var cnt) (Arg.var ane.1) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nLoops,
                Arg.imm 48, ()) } fun ol4 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pLoops,
                Arg.var ol4.1, ()) } fun al4 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var al4.1,
                Arg.imm 24, ()) } fun aah1 =>
              Expr.load i64 (Arg.var aah1.1) fun ahi =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nLoops,
                Arg.imm 48, ()) } fun ol5 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pLoops,
                Arg.var ol5.1, ()) } fun al5 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var al5.1,
                Arg.imm 16, ()) } fun aal =>
              Expr.load i64 (Arg.var aal.1) fun alo =>
              Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons
                  (fun asgn =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nLoops,
                      Arg.imm 48, ()) } fun ol6 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pLoops,
                      Arg.var ol6.1, ()) } fun al6 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var al6.1,
                      Arg.imm 32, ()) } fun aas =>
                    Expr.store (t := i64) (Arg.var asgn.1) (Arg.var aas.1) <|
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nLoops,
                      Arg.imm 48, ()) } fun ol7 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pLoops,
                      Arg.var ol7.1, ()) } fun al7 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var al7.1,
                      Arg.imm 40, ()) } fun aap =>
                    Expr.store (t := i64) (Arg.imm 0) (Arg.var aap.1) <|
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var nLoops,
                      Arg.imm 1, ()) } fun nl1 =>
                    Expr.jump Jif (Arg.var nl1.1, ()))
                  Blocks.nil)
                (fun Jsgn =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
                    (Arg.var ahi, Arg.imm 0, ()) } fun cneg =>
                  Expr.jnz (Arg.var cneg.1)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0,
                      Arg.imm 1, ()) } fun m1 =>
                     Expr.jump Jsgn.1 (Arg.var m1.1, ()))
                    (Expr.group (sig := [[i64]])
                      (fun _ => Blocks.cons (fun a => Expr.jump Jsgn.1 (Arg.var a.1,
                        ())) Blocks.nil)
                      (fun Jsgn2 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                    args := (Arg.var ahi, Arg.imm 0, ()) } fun cpos =>
                        Expr.jnz (Arg.var cpos.1)
                          (Expr.jump Jsgn2.1 (Arg.imm 1, ()))
                          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                                       args := (Arg.var alo, Arg.imm 0, ()) } fun clo =>
                           Expr.jnz (Arg.var clo.1)
                             (Expr.jump Jsgn2.1 (Arg.imm 1, ()))
                             (Expr.jump Jsgn2.1 (Arg.imm 0, ())))))))
            Blocks.nil)
          (fun Jex =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cur, Arg.imm 8,
              ()) } fun ovc =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vis,
              Arg.var ovc.1, ()) } fun avc =>
            Expr.load i64 (Arg.var avc.1) fun vc =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
              (Arg.var vc, Arg.imm 0, ()) } fun cvc =>
            Expr.jnz (Arg.var cvc.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl, args :=
                (Arg.var cnt, Arg.var nHesBv, ()) } fun ccnt =>
               Expr.jnz (Arg.var ccnt.1)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cur,
                   Arg.imm 8, ()) } fun ovs =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vis,
                    Arg.var ovs.1, ()) } fun avs =>
                  Expr.store (t := i64) (Arg.imm 1) (Arg.var avs.1) <|
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cur,
                    Arg.imm 64, ()) } fun oh0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes,
                    Arg.var oh0.1, ()) } fun ah0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ah0.1,
                    Arg.imm 40, ()) } fun afl =>
                  Expr.store (t := i64) (Arg.var nLoops) (Arg.var afl.1) <|
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cur,
                    Arg.imm 64, ()) } fun oh1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes,
                    Arg.var oh1.1, ()) } fun ah1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ah1.1,
                    Arg.imm 48, ()) } fun asg =>
                  Expr.load i64 (Arg.var asg.1) fun sidx =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var sidx,
                    Arg.imm 48, ()) } fun os0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSegs,
                    Arg.var os0.1, ()) } fun as0 =>
                  Expr.load i64 (Arg.var as0.1) fun ua0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var sidx,
                    Arg.imm 48, ()) } fun os1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSegs,
                    Arg.var os1.1, ()) } fun as1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var as1.1,
                    Arg.imm 8, ()) } fun as1f =>
                  Expr.load i64 (Arg.var as1f.1) fun va0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var sidx,
                    Arg.imm 48, ()) } fun os2 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSegs,
                    Arg.var os2.1, ()) } fun as2 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var as2.1,
                    Arg.imm 16, ()) } fun as2f =>
                  Expr.load i64 (Arg.var as2f.1) fun ub0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var sidx,
                    Arg.imm 48, ()) } fun os3 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSegs,
                    Arg.var os3.1, ()) } fun as3 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var as3.1,
                    Arg.imm 24, ()) } fun as3f =>
                  Expr.load i64 (Arg.var as3f.1) fun vb0 =>
                  Expr.group (sig := [[i64, i64, i64, i64]])
                    (fun _ => Blocks.cons
                      (fun (ua, va, ub, vb, ()) =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var ua,
                          Arg.var ub, ()) } fun dneg =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var va,
                          Arg.var vb, ()) } fun vsum =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var nLoops, Arg.imm 48, ()) } fun ola =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pLoops, Arg.var ola.1, ()) } fun ala =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var ala.1, Arg.imm 16, ()) } fun pa2 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var dneg.1, Arg.var vsum.1, ()) } fun plo =>
                        Expr.call (as := [i64, i64]) (bs :=
                          [i64]) "brep_vkce_mul128_hi" (Arg.var dneg.1, Arg.var vsum.1,
                            ()) fun phi =>
                        Expr.call (as := [i64, i64, i64]) (bs :=
                          [i64]) "brep_vkce_add_i128" (Arg.var pa2.1, Arg.var plo.1, Arg.var phi.1,
                            ()) fun _ =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cnt,
                          Arg.imm 1, ()) } fun cnt1 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cur,
                          Arg.imm 64, ()) } fun ohn =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pHes, Arg.var ohn.1, ()) } fun ahn =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var ahn.1, Arg.imm 24, ()) } fun anxt =>
                        Expr.load i64 (Arg.var anxt.1) fun nxt =>
                        Expr.jump Jw.1 (Arg.var nxt, Arg.var cnt1.1, ()))
                      Blocks.nil)
                    (fun Jdir =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cur,
                        Arg.imm 64, ()) } fun ohd =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes,
                        Arg.var ohd.1, ()) } fun ahd =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ahd.1,
                        Arg.imm 56, ()) } fun ads =>
                      Expr.load i64 (Arg.var ads.1) fun ds =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
                        (Arg.var ds, Arg.imm 0, ()) } fun cds =>
                      Expr.jnz (Arg.var cds.1)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var sidx, Arg.imm 48, ()) } fun os4 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var pSegs, Arg.var os4.1, ()) } fun as4 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var as4.1, Arg.imm 16, ()) } fun as4f =>
                         Expr.load i64 (Arg.var as4f.1) fun ua1 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                           (Arg.var sidx, Arg.imm 48, ()) } fun os5 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var pSegs, Arg.var os5.1, ()) } fun as5 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var as5.1, Arg.imm 24, ()) } fun as5f =>
                         Expr.load i64 (Arg.var as5f.1) fun va1 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                           (Arg.var sidx, Arg.imm 48, ()) } fun os6 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var pSegs, Arg.var os6.1, ()) } fun as6 =>
                         Expr.load i64 (Arg.var as6.1) fun ub1 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                           (Arg.var sidx, Arg.imm 48, ()) } fun os7 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var pSegs, Arg.var os7.1, ()) } fun as7 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var as7.1, Arg.imm 8, ()) } fun as7f =>
                         Expr.load i64 (Arg.var as7f.1) fun vb1 =>
                         Expr.jump Jdir.1 (Arg.var ua1, Arg.var va1, Arg.var ub1, Arg.var vb1, ()))
                        (Expr.jump Jdir.1 (Arg.var ua0, Arg.var va0, Arg.var ub0, Arg.var vb0,
                          ()))))
                 (Expr.jump Jex.1 ()))
              (Expr.jump Jex.1 ())))
      Blocks.nil)
    (fun Jw => Expr.jump Jw.1 (Arg.var h, Arg.imm 0, ()))

/-- Helper 11b1: Trace one closed face loop + finalize `out_loops[n_loops]` (keeps every decl `<=
450` L). -/
private theorem vkce_arr_trace_one_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pSegs pHes pLoops visPtr hBv nlBv lw1 lw4 lw5 : BitVec 64}
    {segs : List VkceUvSegModel} {visL : List Nat} {visB : List Bool}
    {hesL : List VkceUvHeModel} {loops : List VkceUvLoopModel}
    {nVerts loopCap : Nat} {Frame : Mem 64 → Prop} {mR mPreW : Mem 64} {Jif : Cont [i64]}
    (hMulHi : Γ.Has "brep_vkce_mul128_hi" vkceMul128HiSpec)
    (hAdd128 : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec)
    (hSegsRo : VkceUvSegRoArrayAt pSegs segs mR)
    (hSegsMax : segs.length ≤ 512) (_hLpCapLt : loopCap < 2 ^ 64)
    (hhLt : hBv.toNat < 2 * segs.length)
    (hVLLen : visL.length = 2 * segs.length) (hVBLen : visB.length = 2 * segs.length)
    (hHLLen : hesL.length = 2 * segs.length)
    (hLpsLen : loops.length = nlBv.toNat) (_hLtCap : loops.length < loopCap)
    (hSegsUv : ∀ s ∈ segs, vkceInUv s.u0 ∧ vkceInUv s.v0 ∧ vkceInUv s.u1 ∧ vkceInUv s.v1)
    (hVisEq : ∀ k, k < 2 * segs.length → visL.getD k 0 = if visB.getD k true then 1 else 0)
    (hBasL : ∀ k, (hk : k < hesL.length) →
      hesL[k].v0 < nVerts ∧ hesL[k].v1 < nVerts ∧ hesL[k].twin < hesL.length ∧
      hesL[k].next < hesL.length ∧ hesL[k].prev < hesL.length ∧
      hesL[k].segId < segs.length ∧ hesL[k].dirSense ≤ 1)
    (hMemPreW :
      let lpBase := pLoops + nlBv * 48#64
      (VkceWord64ArrayAt visPtr visL ⋆ VkceUvHeArrayAt pHes hesL ⋆
       VkceI128At (lpBase + 16#64) (vkabI128OfInt 0) ⋆
       cell64 lpBase hBv ⋆ cell64 (lpBase + 8#64) lw1 ⋆
       cell64 (lpBase + 32#64) lw4 ⋆ cell64 (lpBase + 40#64) lw5 ⋆
       VkceUvLoopArrayAt pLoops loops ⋆ Frame ⋆ Eq mR) mPreW)
    (hPost : ∀ visW visBW hesW newLp mEnd,
      visW.length = 2 * segs.length → visBW.length = 2 * segs.length →
        hesW.length = 2 * segs.length →
      (∀ k, k < 2 * segs.length → visW.getD k 0 = if visBW.getD k true then 1 else 0) →
      (∀ k, (hk : k < hesW.length) →
        hesW[k].v0 < nVerts ∧ hesW[k].v1 < nVerts ∧ hesW[k].twin < hesW.length ∧
        hesW[k].next < hesW.length ∧ hesW[k].prev < hesW.length ∧
        hesW[k].segId < segs.length ∧ hesW[k].dirSense ≤ 1) →
      vkceTraceOneLoop segs loops.length hBv.toNat (2 * segs.length) hBv.toNat visB hesL 0 0 =
        (visBW, hesW, newLp) →
      (VkceWord64ArrayAt visPtr visW ⋆ VkceUvHeArrayAt pHes hesW ⋆
       VkceUvLoopArrayAt pLoops (loops ++ [newLp]) ⋆ Frame ⋆ Eq mR) mEnd →
      Jif (nlBv + 1#64, ()) mEnd) :
    wp Γ Q X (vkceArrTraceOneLoopExpr pSegs pHes pLoops visPtr hBv nlBv (BitVec.ofNat 64 (2 *
      segs.length)) Jif) mPreW := by
  let nHes := 2 * segs.length
  let lpBase := pLoops + nlBv * 48#64
  have hLpOff : pLoops + BitVec.ofNat 64 (48 * loops.length) = lpBase := by
    dsimp only [lpBase]; rw [hLpsLen, vkce_bv64_mul_off]
  have hMPreWH : VkceArr2Hold _ := ⟨hMemPreW⟩; clear hMemPreW
  have hPostH : VkceArr2Hold _ := ⟨hPost⟩; clear hPost
  unfold vkceArrTraceOneLoopExpr
  apply vkce_wp_while_nat (ts := [i64, i64])
    (I := fun (curBv, cntBv, ()) mW =>
      curBv.toNat < nHes ∧ cntBv.toNat ≤ nHes ∧
      ∃ (visW : List Nat) (visBW : List Bool) (hesW : List VkceUvHeModel) (area2 : Int),
        visW.length = nHes ∧ visBW.length = nHes ∧ hesW.length = nHes ∧
        -(cntBv.toNat : Int) * (2 ^ 60 : Int) ≤ area2 ∧
          area2 ≤ (cntBv.toNat : Int) * (2 ^ 60 : Int) ∧
        (∀ k, k < nHes → visW.getD k 0 = if visBW.getD k true then 1 else 0) ∧
        (∀ k, (hk : k < hesW.length) →
          hesW[k].v0 < nVerts ∧ hesW[k].v1 < nVerts ∧ hesW[k].twin < hesW.length ∧
          hesW[k].next < hesW.length ∧ hesW[k].prev < hesW.length ∧
          hesW[k].segId < segs.length ∧ hesW[k].dirSense ≤ 1) ∧
        vkceTraceOneLoop segs loops.length hBv.toNat (nHes -
          cntBv.toNat) curBv.toNat visBW hesW cntBv.toNat area2 =
          vkceTraceOneLoop segs loops.length hBv.toNat nHes hBv.toNat visB hesL 0 0 ∧
        (VkceWord64ArrayAt visPtr visW ⋆ VkceUvHeArrayAt pHes hesW ⋆
         VkceI128At (lpBase + 16#64) (vkabI128OfInt area2) ⋆
         cell64 lpBase hBv ⋆ cell64 (lpBase + 8#64) lw1 ⋆
         cell64 (lpBase + 32#64) lw4 ⋆ cell64 (lpBase + 40#64) lw5 ⋆
         VkceUvLoopArrayAt pLoops loops ⋆ Frame ⋆ Eq mR) mW)
    (V := fun (_, cntBv, ()) _ => nHes - cntBv.toNat)
  · dsimp only [vals, Arg.val]
    have h0N : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨hhLt, by rw [h0N]; omega, visL, visB, hesL, 0, hVLLen, hVBLen, hHLLen,
      by rw [h0N]; omega, by rw [h0N]; omega, hVisEq, hBasL, by rw [h0N]; simp, hMPreWH.val⟩
  · rintro _Jw ⟨curBv, cntBv, ⟨⟩⟩ mW ⟨hCurLt, hCntLe, visW, visBW, hesW, area2,
      hVWLen, hVBWLen, hHWLen, hA2Lo, hA2Hi, hVisWEq, hBasW, hTrW, hMemW⟩ ihW
    have hA2In128 : vkceInI128 area2 := by
      unfold vkceInI128
      have h1 : (cntBv.toNat : Int) * (2 ^ 60 : Int) ≤ 1024 * (2 ^ 60 : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
      omega
    have hMemWH : VkceArr2Hold _ := ⟨hMemW⟩; clear hMemW
    apply wp_join_group (ts := [])
      (P := fun () mEx => mW = mEx ∧ (visBW.getD curBv.toNat true = true ∨ cntBv.toNat = nHes))
    · rintro _ ⟨⟩ _ ⟨rfl, hDone⟩
      have hTrEnd : vkceTraceOneLoop segs loops.length hBv.toNat nHes hBv.toNat visB hesL 0 0 =
          (visBW, hesW, ⟨hBv.toNat, cntBv.toNat, vkabI128OfInt area2, vkceIntSign area2, 0⟩) := by
        rw [← hTrW]
        rcases hDone with hVisT | hCntEq
        · cases hF : nHes - cntBv.toNat with
          | zero => rfl
          | succ f' => unfold vkceTraceOneLoop; rw [hVisT]; rfl
        · rw [hCntEq, Nat.sub_self]; rfl
      obtain ⟨oNe, sNe⟩ := store_cell64 cntBv (fperm% hMemWH.val : (cell64 (lpBase + 8#64) _ ⋆
        _) mW)
      obtain ⟨ma, mb, hu, hdj, ⟨_, _, hcs⟩, hR⟩ :=
        sep_iff.mp (fperm% sNe : (VkceI128At (lpBase + 16#64) (vkabI128OfInt area2) ⋆ _) _)
      have hA2Cells := sep_iff.mpr ⟨ma, mb, hu, hdj, hcs, hR⟩
      have hAdd16_8 : lpBase + 16#64 + 8#64 = lpBase + 24#64 := BitVec.add_assoc ..
      have lAhi := loadVal_cell64 (fperm% hA2Cells : (cell64 (lpBase + 16#64 + 8#64) _ ⋆ _) _)
      rw [hAdd16_8] at lAhi
      have lAlo := loadVal_cell64 (fperm% hA2Cells : (cell64 (lpBase + 16#64) _ ⋆ _) _)
      have hSNeH : VkceArr2Hold _ := ⟨sNe⟩; clear sNe hA2Cells
      have hRgA2 := vkce_i128_ofInt_range hA2In128
      have hValA2 := vkce_i128_val_ofInt hA2In128
      sym =>
        fsteps_nogrp; ftactic => apply vkce_wp_store64 oNe
        fsteps_nogrp; ftactic => apply vkce_wp_load64 lAhi
        fsteps_nogrp; ftactic => apply vkce_wp_load64 lAlo
        fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (sgnBv, ()) ms => storeMem mW i64 (lpBase + 8#64) cntBv = ms ∧
              sgnBv = BitVec.ofInt 64 (vkceIntSign area2))
          · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            obtain ⟨oSgn, sSgn⟩ := store_cell64 (BitVec.ofInt 64 (vkceIntSign area2))
              (fperm% hSNeH.val : (cell64 (lpBase + 32#64) _ ⋆ _) _)
            obtain ⟨oPad, sPad⟩ := store_cell64 0#64 (fperm% sSgn : (cell64 (lpBase + 40#64) _ ⋆
              _) _)
            let newLp : VkceUvLoopModel := ⟨hBv.toNat, cntBv.toNat, vkabI128OfInt area2,
              vkceIntSign area2, 0⟩
            have hSgnI64 : vkceInI64 (vkceIntSign area2) := by
              unfold vkceIntSign;
              split <;> (try split) <;> constructor <;> decide
            obtain ⟨ma, mb, hu, hdj, hC, hR⟩ := sep_iff.mp (fperm% sPad :
              ((cell64 lpBase hBv ⋆ cell64 (lpBase + 8#64) cntBv ⋆
                VkceI128At (lpBase + 16#64) (vkabI128OfInt area2) ⋆
                cell64 (lpBase + 32#64) (BitVec.ofInt 64 (vkceIntSign area2)) ⋆
                cell64 (lpBase + 40#64) 0#64) ⋆ _) _)
            have hLpAt : VkceUvLoopAt (pLoops + BitVec.ofNat 64 (48 * loops.length)) newLp ma := by
              rw [hLpOff]
              refine ⟨hBv.isLt, cntBv.isLt, hSgnI64, by dsimp only [newLp]; omega, ?_⟩
              have h1B : BitVec.ofNat 64 hBv.toNat = hBv := BitVec.eq_of_toNat_eq (by simp)
              have h2B : BitVec.ofNat 64 cntBv.toNat = cntBv := BitVec.eq_of_toNat_eq (by simp)
              simpa [newLp, h1B, h2B] using hC
            have hLpSt := sep_iff.mpr ⟨ma, mb, hu, hdj, hLpAt, hR⟩
            obtain ⟨mc, md, huc, hdjc, hAp, hRest⟩ := sep_iff.mp (fperm% hLpSt :
              ((VkceUvLoopArrayAt pLoops loops ⋆
                VkceUvLoopAt (pLoops + BitVec.ofNat 64 (48 * loops.length)) newLp) ⋆ _) _)
            have hPackLp := sep_iff.mpr ⟨mc, md, huc, hdjc, vkce_loopArray_append hAp, hRest⟩
            have hJFin :=
              hPostH.val visW visBW hesW newLp _ hVWLen hVBWLen hHWLen hVisWEq hBasW hTrEnd (by
                fperm hPackLp)
            clear sSgn sPad hLpSt hPackLp
            sym =>
              fsteps_nogrp; ftactic => apply vkce_wp_store64 oSgn
              fsteps_nogrp; ftactic => apply vkce_wp_store64 oPad
              fsteps_nogrp
          · intro _ _hJsgn; sym =>
              fsteps_nogrp
              · ftactic =>
                  have hNeg : (vkabI128OfInt area2).hi < 0 :=
                    (vkce_bv64_slt_iff hRgA2.2 (⟨by decide, by decide⟩ : vkceInI64 0)).mp hc
                  have hA2Neg : area2 < 0 := by unfold vkabI128Val at hValA2; omega
                  refine ⟨rfl, ?_⟩; unfold vkceIntSign; rw [ite_eq_left hA2Neg]; rfl
              · ftactic =>
                  have hNotNeg := hc
                  apply wp_join_group (ts := [i64])
                    (P := fun (sgnBv, ()) ms => storeMem mW i64 (lpBase + 8#64) cntBv = ms ∧
                      sgnBv = BitVec.ofInt 64 (vkceIntSign area2))
                  · rintro _ ⟨sgnBv, ⟨⟩⟩ ms hP; exact _hJsgn (sgnBv, ()) ms hP
                  · intro _ _; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hPos : 0 < (vkabI128OfInt area2).hi :=
                            (vkce_bv64_slt_iff (⟨by decide, by decide⟩ : vkceInI64 0) hRgA2.2).mp hc
                          have hA2Pos : 0 < area2 := by unfold vkabI128Val at hValA2; omega
                          refine ⟨rfl, ?_⟩; unfold vkceIntSign;
                            rw [ite_eq_right (by omega), ite_eq_left hA2Pos]; rfl
                      · ftactic =>
                          rename_i hNotPos
                          have hHi0 : (vkabI128OfInt area2).hi = 0 := by
                            have hGe : ¬ (vkabI128OfInt area2).hi < 0 := fun h => by
                              have hT := (vkce_bv64_slt_iff hRgA2.2 (⟨by decide,
                                by decide⟩ : vkceInI64 0)).mpr h
                              change (BitVec.ofInt 64 _).slt (0 : BitVec 64) = true at hT
                              rw [hT] at hNotNeg; cases hNotNeg
                            have hLe : ¬ 0 < (vkabI128OfInt area2).hi := fun h => by
                              have hT := (vkce_bv64_slt_iff (⟨by decide,
                                by decide⟩ : vkceInI64 0) hRgA2.2).mpr h
                              change (0 : BitVec 64).slt (BitVec.ofInt 64 _) = true at hT
                              rw [hT] at hNotPos; cases hNotPos
                            omega
                          have hLoPos : 0 < (vkabI128OfInt area2).lo := by
                            by_cases h0 : (vkabI128OfInt area2).lo = 0
                            · exfalso; exact hc (by rw [h0]; rfl)
                            · omega
                          have hA2Pos : 0 < area2 := by
                            unfold vkabI128Val at hValA2;
                            rw [hHi0] at hValA2; omega
                          refine ⟨rfl, ?_⟩; unfold vkceIntSign;
                            rw [ite_eq_right (by omega), ite_eq_left hA2Pos]; rfl
                      · ftactic =>
                          rename_i hNotPos
                          have hHi0 : (vkabI128OfInt area2).hi = 0 := by
                            have hGe : ¬ (vkabI128OfInt area2).hi < 0 := fun h => by
                              have hT := (vkce_bv64_slt_iff hRgA2.2 (⟨by decide,
                                by decide⟩ : vkceInI64 0)).mpr h
                              change (BitVec.ofInt 64 _).slt (0 : BitVec 64) = true at hT
                              rw [hT] at hNotNeg; cases hNotNeg
                            have hLe : ¬ 0 < (vkabI128OfInt area2).hi := fun h => by
                              have hT := (vkce_bv64_slt_iff (⟨by decide,
                                by decide⟩ : vkceInI64 0) hRgA2.2).mpr h
                              change (0 : BitVec 64).slt (BitVec.ofInt 64 _) = true at hT
                              rw [hT] at hNotPos; cases hNotPos
                            omega
                          have hLo0 : (vkabI128OfInt area2).lo = 0 := by
                            have := congrArg BitVec.toNat hc;
                              rw [vkce_bv64_ofNat_toNat hRgA2.1] at this; exact this
                          have hA20 : area2 = 0 := by
                            unfold vkabI128Val at hValA2;
                            rw [hHi0, hLo0] at hValA2; omega
                          refine ⟨rfl, ?_⟩; unfold vkceIntSign; rw [hA20]; rfl
    · intro _Jex _hJex
      have hLoadVc := vkce_word64Array_load (fperm% hMemWH.val : (VkceWord64ArrayAt visPtr visW ⋆
        _) mW) (k := curBv.toNat) (by omega)
      rw [← vkce_bv64_mul_off visPtr curBv 8] at hLoadVc
      sym =>
        fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadVc.2
        fsteps_nogrp
        · ftactic =>
            rename_i hVc0B
            have hVc0 : visW[curBv.toNat]'(by omega) = 0 := by
              have := congrArg BitVec.toNat hVc0B; rw [vkce_bv64_ofNat_toNat hLoadVc.1] at this;
                exact this
            have hVBWFalse : visBW.getD curBv.toNat true = false := by
              have hEq := hVisWEq curBv.toNat hCurLt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
                hVc0] at hEq
              cases hv : visBW.getD curBv.toNat true
              · rfl
              · rw [hv] at hEq; simp at hEq
            have hCntLt : cntBv.toNat < nHes := by rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
            have hFuelW : nHes - cntBv.toNat = (nHes - (cntBv.toNat + 1)) + 1 := by omega
            rw [hFuelW] at hTrW; conv at hTrW => lhs; unfold vkceTraceOneLoop
            rw [hVBWFalse] at hTrW; simp only [Bool.false_eq_true, ↓reduceIte] at hTrW
            obtain ⟨oVis1, sVis1⟩ :=
              vkce_word64Array_store (fperm% hMemWH.val : (VkceWord64ArrayAt visPtr visW ⋆ _) mW)
              (k := curBv.toNat) (v := 1) (by omega) (by decide)
            rw [← vkce_bv64_mul_off visPtr curBv 8] at oVis1 sVis1
            obtain ⟨oFl, sFl⟩ :=
              vkce_heArray_store_faceLoop (fperm% sVis1 : (VkceUvHeArrayAt pHes hesW ⋆ _) _)
              (k := curBv.toNat) (v := nlBv.toNat) (by omega) nlBv.isLt
            rw [← vkce_bv64_mul_off pHes curBv 64] at oFl sFl
            rw [show BitVec.ofNat 64 nlBv.toNat = nlBv from BitVec.eq_of_toNat_eq (by simp)] at sFl
            let visW1 := visW.set curBv.toNat 1
            let visBW1 := visBW.set curBv.toNat true
            let hesW1 := hesW.set curBv.toNat { hesW[curBv.toNat]'(by omega) with faceLoop :=
              nlBv.toNat }
            have hCurLt1 : curBv.toNat < hesW1.length := by simp [hesW1]; omega
            have hLoadHe1 := vkce_heArray_load sFl hCurLt1
            dsimp only at hLoadHe1
            rw [← vkce_bv64_mul_off pHes curBv 64] at hLoadHe1
            have hHe1Eq : hesW1[curBv.toNat]'hCurLt1 = { hesW[curBv.toNat]'(by omega)
              with faceLoop := nlBv.toNat } :=
              List.getElem_set_self hCurLt1
            let sidx := (hesW[curBv.toNat]'(by omega)).segId
            have hSidxLt : sidx < segs.length := (hBasW curBv.toNat (by omega)).2.2.2.2.2.1
            have hSegsW1 := vkce_arr_seg_frame (fperm% sFl : (_ ⋆ Eq mR) _) hSegsRo
            have hLoadSeg := hSegsW1 sidx hSidxLt
            have hSegOff : pSegs + BitVec.ofNat 64 sidx * 48#64 = pSegs +
              BitVec.ofNat 64 (48 * sidx) := by
              rw [vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
            rw [← hSegOff] at hLoadSeg
            have hSegUv := hSegsUv (segs[sidx]'hSidxLt) (List.getElem_mem hSidxLt)
            have hSFlH : VkceArr2Hold _ := ⟨sFl⟩; clear sVis1 sFl
            sym =>
              fsteps_nogrp; ftactic => apply vkce_wp_store64 oVis1
              fsteps_nogrp; ftactic => apply vkce_wp_store64 oFl
              fsteps_nogrp; ftactic => apply vkce_wp_load64 (by simpa [hHe1Eq,
                sidx] using hLoadHe1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadSeg.2.2.2.2.2.2.1
              fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadSeg.2.2.2.2.2.2.2.1
              fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadSeg.2.2.2.2.2.2.2.2.1
              fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadSeg.2.2.2.2.2.2.2.2.2.1
              fsteps_nogrp; ftactic =>
                let ptsCur := vkceHePts segs (hesW[curBv.toNat]'(by omega))
                let ua := ptsCur.1; let va := ptsCur.2.1; let ub := ptsCur.2.2.1;
                  let vb := ptsCur.2.2.2
                have hPtsUv : vkceInUv ua ∧ vkceInUv va ∧ vkceInUv ub ∧ vkceInUv vb := by
                  dsimp only [ua, va, ub, vb, ptsCur, vkceHePts]
                  have hGd : segs.getD sidx default = segs[sidx]'hSidxLt := by
                    simp [List.getD_eq_getElem?_getD, hSidxLt]
                  rw [show (hesW[curBv.toNat]'(by omega)).segId = sidx from rfl, hGd]
                  split
                  · exact hSegUv
                  · exact ⟨hSegUv.2.2.1, hSegUv.2.2.2, hSegUv.1, hSegUv.2.1⟩
                apply wp_join_group (ts := [i64, i64, i64, i64])
                  (P := fun (u0B, v0B, u1B, v1B, ()) md =>
                    storeMem (storeMem mW i64 (visPtr + curBv * 8#64) 1#64)
                      i64 (pHes + curBv * 64#64 + 40#64) nlBv = md ∧
                    u0B = BitVec.ofInt 64 ua ∧ v0B = BitVec.ofInt 64 va ∧
                    u1B = BitVec.ofInt 64 ub ∧ v1B = BitVec.ofInt 64 vb)
                · rintro _ ⟨_, _, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
                  have hMul :=
                    vkce_area2_contrib_mul128 hPtsUv.1 hPtsUv.2.1 hPtsUv.2.2.1 hPtsUv.2.2.2
                  dsimp only at hMul
                  have hContribEq : (ua - ub) * (va + vb) =
                    vkceHeArea2Contrib segs (hesW[curBv.toNat]'(by omega)) := rfl
                  have hA2New128 : vkceInI128 (area2 + (ua - ub) * (va + vb)) := by
                    unfold vkceInI128
                    have hCnt1024 : cntBv.toNat ≤ 1024 := by dsimp only [nHes] at hCntLt; omega
                    have hNeg0 : -(cntBv.toNat : Int) * (2 ^ 60 : Int) =
                      -((cntBv.toNat : Int) * (2 ^ 60 : Int)) :=
                      Int.neg_mul _ _
                    rw [hNeg0] at hA2Lo
                    have h1 : (cntBv.toNat : Int) * (2 ^ 60 : Int) ≤
                      (1024 : Int) * (2 ^ 60 : Int) :=
                      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
                    have hALo : -((1024 : Int) * (2 ^ 60 : Int)) ≤ area2 :=
                      Int.le_trans (Int.neg_le_neg h1) hA2Lo
                    have hAHi : area2 ≤ (1024 : Int) * (2 ^ 60 : Int) := Int.le_trans hA2Hi h1
                    have hMLo : -(2 ^ 60 : Int) ≤ (ua - ub) * (va + vb) := hMul.1
                    have hMHi : (ua - ub) * (va + vb) ≤ (2 ^ 60 : Int) := hMul.2.1
                    have hSumLo : -((1024 : Int) * (2 ^ 60 : Int)) + -(2 ^ 60 : Int) ≤ area2 + (ua -
                      ub) * (va + vb) :=
                      Int.add_le_add hALo hMLo
                    have hSumHi : area2 + (ua - ub) * (va + vb) ≤ (1024 : Int) * (2 ^ 60 : Int) +
                      (2 ^ 60 : Int) :=
                      Int.add_le_add hAHi hMHi
                    exact ⟨Int.le_trans (by decide) hSumLo, Int.lt_of_le_of_lt hSumHi (by decide)⟩
                  sym =>
                    fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hMulHi;
                        dsimp only [vals, Arg.val, vkceMul128HiSpec]
                    fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hAdd128;
                        dsimp only [vals, Arg.val, vkceAddI128Spec]
                      refine ⟨vkabI128OfInt area2, _, ?_,
                        (fperm% hSFlH.val : (VkceI128At (lpBase + 16#64) _ ⋆ _) _), ?_⟩
                      · rw [vkce_i128_val_ofInt hA2In128, hMul.2.2]; exact hA2New128
                      · intro mA2 hMemA2
                        rw [vkce_i128_val_ofInt hA2In128, hMul.2.2] at hMemA2
                        have hLoadNxt :=
                          vkce_heArray_load (fperm% hMemA2 : (VkceUvHeArrayAt pHes hesW1 ⋆
                            _) mA2) hCurLt1
                        dsimp only at hLoadNxt
                        rw [← vkce_bv64_mul_off pHes curBv 64, hHe1Eq] at hLoadNxt
                        have hMemA2H : VkceArr2Hold _ := ⟨hMemA2⟩; clear hMemA2
                        sym =>
                          fsteps_nogrp; ftactic =>
                            apply vkce_wp_load64 hLoadNxt.2.2.2.2.2.2.2.2.2.2.2.1
                          fsteps_nogrp; ftactic =>
                            have hNxtLt : (hesW[curBv.toNat]'(by omega)).next < nHes := by
                              have := (hBasW curBv.toNat (by omega)).2.2.2.1; omega
                            have hcnt1 : (cntBv + (1 : BitVec 64)).toNat = cntBv.toNat + 1 :=
                              vkce_bv64_add1_toNat (x := cntBv) (by omega)
                            have hAddC : ((cntBv.toNat + 1 : Nat) : Int) * (2 ^ 60 : Int) =
                                (cntBv.toNat : Int) * (2 ^ 60 : Int) + (2 ^ 60 : Int) := by
                              rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
                            have hNegC : -((cntBv.toNat + 1 : Nat) : Int) * (2 ^ 60 : Int) =
                                -((cntBv.toNat : Int) * (2 ^ 60 : Int)) - (2 ^ 60 : Int) := by
                              rw [Int.neg_mul, hAddC]; omega
                            have hNeg0 : -(cntBv.toNat : Int) * (2 ^ 60 : Int) =
                              -((cntBv.toNat : Int) * (2 ^ 60 : Int)) :=
                              Int.neg_mul _ _
                            have hLoStep : -((cntBv.toNat + 1 : Nat) : Int) * (2 ^ 60 : Int) ≤
                              area2 + (ua - ub) * (va + vb) := by
                              rw [hNegC]; rw [hNeg0] at hA2Lo
                              have hS := Int.add_le_add hA2Lo hMul.1
                              rw [Int.sub_eq_add_neg]; exact hS
                            have hHiStep : area2 + (ua - ub) * (va + vb) ≤ ((cntBv.toNat +
                              1 : Nat) : Int) * (2 ^ 60 : Int) := by
                              rw [hAddC]; exact Int.add_le_add hA2Hi hMul.2.1
                            refine ⟨⟨by rw [vkce_bv64_ofNat_toNat (by omega)]; exact hNxtLt,
                              by rw [hcnt1]; omega, visW1, visBW1, hesW1,
                              area2 + (ua - ub) * (va + vb),
                              by simp [visW1, hVWLen], by simp [visBW1, hVBWLen],
                              by simp [hesW1, hHWLen],
                              by rw [hcnt1]; exact hLoStep,
                              by rw [hcnt1]; exact hHiStep,
                              ?_, ?_, ?_, ?_⟩, by rw [hcnt1]; omega⟩
                            · intro k hk
                              rw [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by simp [visW1, hVWLen]; omega),
                                  Option.getD_some,
                                List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by simp [visBW1, hVBWLen]; omega),
                                    Option.getD_some]
                              by_cases heq : k = curBv.toNat
                              · subst heq; simp [visW1, visBW1]
                              · simp only [visW1, visBW1, List.getElem_set_ne (Ne.symm heq)]
                                have h := hVisWEq k hk
                                rwa [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by omega), Option.getD_some,
                                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                                    Option.getD_some] at h
                            · intro k hk
                              have hk' : k < hesW.length := by simp [hesW1] at hk; exact hk
                              rw [show hesW1.length = hesW.length from List.length_set ..]
                              by_cases heq : k = curBv.toNat
                              · subst heq; simp only [hesW1, List.getElem_set_self];
                                  exact hBasW curBv.toNat hk'
                              · simp only [hesW1, List.getElem_set_ne (Ne.symm heq)];
                                  exact hBasW k hk'
                            · rw [vkce_bv64_ofNat_toNat (by omega), hcnt1, hContribEq]
                              have hGd : hesW.getD curBv.toNat default =
                                hesW[curBv.toNat]'(by omega) := by
                                simp [List.getD_eq_getElem?_getD,
                                  show curBv.toNat < hesW.length by omega]
                              rw [hGd] at hTrW
                              simpa [visBW1, hesW1, hLpsLen] using hTrW
                            · have := hMemA2H.val; fperm this
                · intro _ _; sym =>
                    fsteps_nogrp; ftactic =>
                      apply vkce_wp_load64 (by simpa [hHe1Eq]
                        using hLoadHe1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
                    fsteps_nogrp
                    · ftactic =>
                        have hDsNe0 : (hesW[curBv.toNat]'(by omega)).dirSense ≠ 0 := fun h0 =>
                          hc (by rw [h0]; rfl)
                        sym =>
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadSeg.2.2.2.2.2.2.2.2.1
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadSeg.2.2.2.2.2.2.2.2.2.1
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadSeg.2.2.2.2.2.2.1
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadSeg.2.2.2.2.2.2.2.1
                          fsteps_nogrp; ftactic =>
                            have hGd : segs.getD sidx default = segs[sidx]'hSidxLt := by
                              simp [List.getD_eq_getElem?_getD, hSidxLt]
                            simp only [ua, va, ub, vb, ptsCur, vkceHePts,
                              show (hesW[curBv.toNat]'(by omega)).segId = sidx from rfl, hGd,
                                hDsNe0, ↓reduceIte]
                            exact ⟨trivial, trivial, trivial, trivial, trivial⟩
                    · ftactic =>
                        have hDs0 : (hesW[curBv.toNat]'(by omega)).dirSense = 0 := by
                          have := congrArg BitVec.toNat hc
                          rw [vkce_bv64_ofNat_toNat (by have :=
                            (hBasW curBv.toNat (by omega)).2.2.2.2.2.2; omega)] at this; exact this
                        have hGd : segs.getD sidx default = segs[sidx]'hSidxLt := by
                          simp [List.getD_eq_getElem?_getD, hSidxLt]
                        simp only [ua, va, ub, vb, ptsCur, vkceHePts,
                          show (hesW[curBv.toNat]'(by omega)).segId = sidx from rfl, hGd, hDs0,
                            ↓reduceIte]
                        exact ⟨trivial, trivial, trivial, trivial, trivial⟩
        · ftactic =>
            have hCntEq : cntBv.toNat = nHes := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
            exact ⟨rfl, Or.inr hCntEq⟩
        · ftactic =>
            have hVcNe0 : visW[curBv.toNat]'(by omega) ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
            have hVBWT : visBW.getD curBv.toNat true = true := by
              have hEq := hVisWEq curBv.toNat hCurLt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some] at hEq
              cases hv : visBW.getD curBv.toNat true
              · rw [hv] at hEq; simp at hEq; exact absurd hEq hVcNe0
              · rfl
            exact ⟨rfl, Or.inl hVBWT⟩

/-- Pure memory-repack helper for the OK exit of `vkce_arr_trace_all_loops_wp`. -/
private theorem vkce_arr_trace_pack_ok
    {pScr vPtr oPtr visPtr pHes pLoops : BitVec 64}
    {vCap nHes heCap loopCap pad0 : Nat}
    {verts : List VkceUvPtModel} {vis : List Nat}
    {hes2 : List VkceUvHeModel} {loops : List VkceUvLoopModel}
    {R : Mem 64 → Prop} {mR mx : Mem 64}
    (hRmR : R mR) (hHeCap : nHes ≤ heCap)
    (hVL : vis.length = nHes) (hHL : hes2.length = nHes)
    (hm : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes loops.length pad0 ⋆
      VkceWord64ArrayAt visPtr vis ⋆ VkceUvHeArrayAt pHes hes2 ⋆
      VkceUvLoopArrayAt pLoops loops ⋆
      VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length)) (loopCap - loops.length) ⋆
      (VkceUvPtArrayAt vPtr verts ⋆
       VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
       VkceWord64Slots oPtr heCap ⋆
       VkceWord64Slots (visPtr + BitVec.ofNat 64 (8 * nHes)) (heCap - nHes) ⋆
       VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes) ⋆ Eq mR)) mx) :
    (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length hes2.length loops.length pad0 ⋆
     VkceUvPtArrayAt vPtr verts ⋆
     VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
     VkceWord64Slots oPtr heCap ⋆ VkceWord64Slots visPtr heCap ⋆
     VkceUvHeArrayAt pHes hes2 ⋆
     VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes2.length)) (heCap - hes2.length) ⋆
     VkceUvLoopArrayAt pLoops loops ⋆
     VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length)) (loopCap - loops.length) ⋆
     R) mx := by
  let RestOk : Mem 64 → Prop :=
    VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes loops.length pad0 ⋆
    VkceUvPtArrayAt vPtr verts ⋆
    VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
    VkceWord64Slots oPtr heCap ⋆ VkceUvHeArrayAt pHes hes2 ⋆
    VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes) ⋆
    VkceUvLoopArrayAt pLoops loops ⋆
    VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length)) (loopCap - loops.length)
  have h1 : (VkceWord64ArrayAt visPtr vis ⋆
      (VkceWord64Slots (visPtr + BitVec.ofNat 64 (8 * nHes)) (heCap - nHes) ⋆
       (Eq mR ⋆ RestOk))) mx := by dsimp only [RestOk]; fperm hm
  obtain ⟨m1, m2, hu1, hdj1, hVA, h2⟩ := sep_iff.mp h1
  have hVS := vkce_word64Array_to_slots hVA; rw [hVL] at hVS
  have h3 : ((VkceWord64Slots visPtr nHes ⋆
      VkceWord64Slots (visPtr + BitVec.ofNat 64 (8 * nHes)) (heCap - nHes)) ⋆
      (Eq mR ⋆ RestOk)) mx := by
    have ht := sep_iff.mpr ⟨m1, m2, hu1, hdj1, hVS, h2⟩; fperm ht
  obtain ⟨m3, m4, hu3, hdj3, hVJ, h4⟩ := sep_iff.mp h3
  obtain ⟨m5, m6, hu5, hdj5, rfl, hRest⟩ := sep_iff.mp h4
  have hFin : (VkceWord64Slots visPtr heCap ⋆ (R ⋆ RestOk)) mx :=
    sep_iff.mpr ⟨m3, m4, hu3, hdj3, vkce_word64Slots_join hHeCap hVJ,
      sep_iff.mpr ⟨mR, m6, hu5, hdj5, hRmR, hRest⟩⟩
  dsimp only [RestOk] at hFin; rw [hHL]; fperm hFin

/-- Pure memory-repack helper for the capacity-fail exit of `vkce_arr_trace_all_loops_wp`. -/
private theorem vkce_arr_trace_pack_fail
    {pScr vPtr oPtr visPtr pHes pLoops : BitVec 64}
    {vCap nHes heCap loopCap nL0 pad0 : Nat}
    {verts : List VkceUvPtModel} {vis : List Nat}
    {hesC : List VkceUvHeModel} {loops : List VkceUvLoopModel}
    {R : Mem 64 → Prop} {mR mx : Mem 64}
    (hRmR : R mR) (hVertsLe : verts.length ≤ vCap) (hHeCap : nHes ≤ heCap)
    (hVL : vis.length = nHes) (hHL : hesC.length = nHes) (hLL : loops.length ≤ loopCap)
    (hm : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0 ⋆
      VkceWord64ArrayAt visPtr vis ⋆ VkceUvHeArrayAt pHes hesC ⋆
      VkceUvLoopArrayAt pLoops loops ⋆
      VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length)) (loopCap - loops.length) ⋆
      (VkceUvPtArrayAt vPtr verts ⋆
       VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
       VkceWord64Slots oPtr heCap ⋆
       VkceWord64Slots (visPtr + BitVec.ofNat 64 (8 * nHes)) (heCap - nHes) ⋆
       VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes) ⋆ Eq mR)) mx) :
    (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0 ⋆
     VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr heCap ⋆
     VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes heCap ⋆
     VkceUvLoopSlots pLoops loopCap ⋆ R) mx := by
  have hVisP : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
      (VkceWord64ArrayAt visPtr vis ⋆
       VkceWord64Slots (visPtr + BitVec.ofNat 64 (8 * nHes)) (heCap - nHes) ⋆ P) mz →
      (VkceWord64Slots visPtr heCap ⋆ P) mz := by
    intro P mz hz
    have h1 : (VkceWord64ArrayAt visPtr vis ⋆
        (VkceWord64Slots (visPtr + BitVec.ofNat 64 (8 * nHes)) (heCap - nHes) ⋆ P)) mz := by
      fperm hz
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp h1
    have hS := vkce_word64Array_to_slots hA; rw [hVL] at hS
    have h2 : ((VkceWord64Slots visPtr nHes ⋆
        VkceWord64Slots (visPtr + BitVec.ofNat 64 (8 * nHes)) (heCap - nHes)) ⋆ P) mz := by
      have := sep_iff.mpr ⟨m1, m2, hu, hdj, hS, hB⟩; fperm this
    obtain ⟨m3, m4, hu3, hdj3, hJ, hP⟩ := sep_iff.mp h2
    exact sep_iff.mpr ⟨m3, m4, hu3, hdj3, vkce_word64Slots_join hHeCap hJ, hP⟩
  have hPtP : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
      (VkceUvPtArrayAt vPtr verts ⋆
       VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆ P) mz →
      (VkceUvPtSlots vPtr vCap ⋆ P) mz := by
    intro P mz hz
    have h1 : (VkceUvPtArrayAt vPtr verts ⋆
        (VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length))
          (vCap - verts.length) ⋆ P)) mz := by fperm hz
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp h1
    have h2 : ((VkceUvPtSlots vPtr verts.length ⋆
        VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length))
          (vCap - verts.length)) ⋆ P) mz := by
      have := sep_iff.mpr ⟨m1, m2, hu, hdj, vkce_ptArray_to_slots hA, hB⟩; fperm this
    obtain ⟨m3, m4, hu3, hdj3, hJ, hP⟩ := sep_iff.mp h2
    exact sep_iff.mpr ⟨m3, m4, hu3, hdj3, vkce_ptSlots_join hVertsLe hJ, hP⟩
  have hHeP : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
      (VkceUvHeArrayAt pHes hesC ⋆
       VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes) ⋆ P) mz →
      (VkceUvHeSlots pHes heCap ⋆ P) mz := by
    intro P mz hz
    have h1 : (VkceUvHeArrayAt pHes hesC ⋆
        (VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes) ⋆ P)) mz := by fperm hz
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp h1
    have hS := vkce_heArray_to_slots hA; rw [hHL] at hS
    have h2 : ((VkceUvHeSlots pHes nHes ⋆
        VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (heCap - nHes)) ⋆ P) mz := by
      have := sep_iff.mpr ⟨m1, m2, hu, hdj, hS, hB⟩; fperm this
    obtain ⟨m3, m4, hu3, hdj3, hJ, hP⟩ := sep_iff.mp h2
    exact sep_iff.mpr ⟨m3, m4, hu3, hdj3, vkce_heSlots_join hHeCap hJ, hP⟩
  have hLpP : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
      (VkceUvLoopArrayAt pLoops loops ⋆
       VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length))
         (loopCap - loops.length) ⋆ P) mz →
      (VkceUvLoopSlots pLoops loopCap ⋆ P) mz := by
    intro P mz hz
    have h1 : (VkceUvLoopArrayAt pLoops loops ⋆
        (VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length))
          (loopCap - loops.length) ⋆ P)) mz := by fperm hz
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp h1
    have h2 : ((VkceUvLoopSlots pLoops loops.length ⋆
        VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length))
          (loopCap - loops.length)) ⋆ P) mz := by
      have := sep_iff.mpr ⟨m1, m2, hu, hdj, vkce_loopArray_to_slots hA, hB⟩; fperm this
    obtain ⟨m3, m4, hu3, hdj3, hJ, hP⟩ := sep_iff.mp h2
    exact sep_iff.mpr ⟨m3, m4, hu3, hdj3, vkce_loopSlots_join hLL hJ, hP⟩
  have s1 := hVisP (fperm% hm)
  have s2 := hPtP (fperm% s1)
  have s3 := hHeP (fperm% s2)
  have s4 := hLpP (fperm% s3)
  have s5 : (Eq mR ⋆ (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0 ⋆
      VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr heCap ⋆
      VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes heCap ⋆
      VkceUvLoopSlots pLoops loopCap)) mx := by fperm s4
  obtain ⟨m1, m2, hu, hdj, rfl, hRest⟩ := sep_iff.mp s5
  have s6 := sep_iff.mpr ⟨mR, m2, hu, hdj, hRmR, hRest⟩; fperm s6

/-- Helper 11b: Trace all closed face loops (Loops 4 & 5 + `scr->n_loops` + return 1). -/
@[expose] public def vkceArrTraceAllLoopsExpr
    (pDesc pSegs pHes pLoops pScr nHesBv : BitVec 64) :
    Expr Val Cont [i64] :=
  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.imm 24,
    ()) } fun pv =>
   Expr.load i64 (Arg.var pv.1) fun vis =>
   Expr.group (sig := [[i64]])
     (fun Jz => Blocks.cons
       (fun h =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl, args :=
           (Arg.var h.1, Arg.var nHesBv, ()) } fun cz =>
         Expr.jnz (Arg.var cz.1)
           (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var h.1,
             Arg.imm 8, ()) } fun oz =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vis,
              Arg.var oz.1, ()) } fun az =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var az.1) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var h.1,
              Arg.imm 1, ()) } fun h1 =>
            Expr.jump Jz.1 (Arg.var h1.1, ()))
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pDesc,
             Arg.imm 24, ()) } fun plc =>
            Expr.load i64 (Arg.var plc.1) fun loopCap =>
            Expr.group (sig := [[i64, i64]])
              (fun Jl => Blocks.cons
                (fun (h, nLoops, ()) =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl, args :=
                    (Arg.var h, Arg.var nHesBv, ()) } fun cl =>
                  Expr.jnz (Arg.var cl.1)
                    (Expr.group (sig := [[i64]])
                      (fun _ => Blocks.cons
                        (fun nl' =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                            (Arg.var h, Arg.imm 1, ()) } fun h1 =>
                          Expr.jump Jl.1 (Arg.var h1.1, Arg.var nl'.1, ()))
                        Blocks.nil)
                      (fun Jif =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var h, Arg.imm 8, ()) } fun ov =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var vis, Arg.var ov.1, ()) } fun av =>
                        Expr.load i64 (Arg.var av.1) fun vh =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                                    args := (Arg.var vh, Arg.imm 0, ()) } fun cv =>
                        Expr.jnz (Arg.var cv.1)
                          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 .bool rfl,
                                       args := (Arg.var nLoops, Arg.var loopCap, ()) } fun ccap =>
                           Expr.jnz (Arg.var ccap.1) (Expr.ret (Arg.imm 5, ()))
                             (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                               (Arg.var nLoops, Arg.imm 48, ()) } fun ol0 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var pLoops, Arg.var ol0.1, ()) } fun al0 =>
                              Expr.store (t := i64) (Arg.var h) (Arg.var al0.1) <|
                              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                                (Arg.var nLoops, Arg.imm 48, ()) } fun ol1 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var pLoops, Arg.var ol1.1, ()) } fun al1 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var al1.1, Arg.imm 16, ()) } fun aa0 =>
                              Expr.store (t := i64) (Arg.imm 0) (Arg.var aa0.1) <|
                              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                                (Arg.var nLoops, Arg.imm 48, ()) } fun ol2 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var pLoops, Arg.var ol2.1, ()) } fun al2 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                (Arg.var al2.1, Arg.imm 24, ()) } fun aa2 =>
                              Expr.store (t := i64) (Arg.imm 0) (Arg.var aa2.1) <|
                              vkceArrTraceOneLoopExpr pSegs pHes pLoops vis h nLoops nHesBv
                                Jif.1))
                          (Expr.jump Jif.1 (Arg.var nLoops, ()))))
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                      (Arg.var pScr, Arg.imm 48, ()) } fun pnl =>
                     Expr.store (t := i64) (Arg.var nLoops) (Arg.var pnl.1) <|
                     Expr.ret (Arg.imm 1, ())))
                Blocks.nil)
              (fun Jl => Expr.jump Jl.1 (Arg.imm 0, Arg.imm 0, ()))))
       Blocks.nil)
     (fun Jz => Expr.jump Jz.1 (Arg.imm 0, ())))

public theorem vkce_arr_trace_all_loops_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pDesc pSegs pHes pLoops pScr vPtr oPtr visPtr nHesBv : BitVec 64}
    {desc : VkceUvArrDescModel} {segs : List VkceUvSegModel}
    {verts : List VkceUvPtModel} {hes1 : List VkceUvHeModel}
    {vCap nL0 pad0 : Nat} {R : Mem 64 → Prop} {mR m0 : Mem 64}
    (hMulHi : Γ.Has "brep_vkce_mul128_hi" vkceMul128HiSpec)
    (hAdd128 : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec)
    (hRmR : R mR)
    (hDescRo : VkceUvArrDescRoAt pDesc desc mR)
    (hSegsRo : VkceUvSegRoArrayAt pSegs segs mR)
    (hSegs1 : 1 ≤ segs.length) (hSegsMax : segs.length ≤ 512)
    (hVertsLe : verts.length ≤ vCap) (hHeCap : 2 * segs.length ≤ desc.heCap)
    (_hLoopCap : 1 ≤ desc.loopCap)
    (hHesLen : hes1.length = 2 * segs.length)
    (hnHesBv : nHesBv = BitVec.ofNat 64 (2 * segs.length))
    (hSegsUv : ∀ s ∈ segs, vkceInUv s.u0 ∧ vkceInUv s.v0 ∧ vkceInUv s.u1 ∧ vkceInUv s.v1)
    (hBas1 : ∀ h, (hh : h < hes1.length) →
      hes1[h].v0 < verts.length ∧ hes1[h].v1 < verts.length ∧ hes1[h].twin < hes1.length ∧
      hes1[h].next < hes1.length ∧ hes1[h].prev < hes1.length ∧
      hes1[h].segId < segs.length ∧ hes1[h].dirSense ≤ 1)
    (hMem0 : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length hes1.length nL0 pad0 ⋆
      VkceUvPtArrayAt vPtr verts ⋆
      VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
      VkceWord64Slots oPtr desc.heCap ⋆
      VkceWord64Slots visPtr desc.heCap ⋆
      VkceUvHeArrayAt pHes hes1 ⋆
      VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes1.length)) (desc.heCap - hes1.length) ⋆
      VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR) m0)
    (hPostOk : ∀ hes2 loops, vkceTraceAllLoops segs hes1 desc.loopCap = some (hes2, loops) →
      ∀ m', (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr
          verts.length hes2.length loops.length pad0 ⋆
        VkceUvPtArrayAt vPtr verts ⋆
        VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
        VkceWord64Slots oPtr desc.heCap ⋆ VkceWord64Slots visPtr desc.heCap ⋆
        VkceUvHeArrayAt pHes hes2 ⋆
        VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes2.length)) (desc.heCap - hes2.length) ⋆
        VkceUvLoopArrayAt pLoops loops ⋆
        VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length)) (desc.loopCap -
          loops.length) ⋆
        R) m' → Q (1#64, ()) m')
    (hPostNone : vkceTraceAllLoops segs hes1 desc.loopCap = none →
      ∀ m' nV' nH' nL',
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV' nH' nL' pad0 ⋆
         VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr desc.heCap ⋆
         VkceWord64Slots visPtr desc.heCap ⋆ VkceUvHeSlots pHes desc.heCap ⋆
         VkceUvLoopSlots pLoops desc.loopCap ⋆ R) m' → Q (5#64, ()) m') :
    wp Γ Q X
      (vkceArrTraceAllLoopsExpr pDesc pSegs pHes pLoops pScr nHesBv) m0 := by
  unfold vkceArrTraceAllLoopsExpr
  subst hnHesBv
  let nHes := 2 * segs.length
  let StaticF : Mem 64 → Prop :=
    VkceUvPtArrayAt vPtr verts ⋆
    VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
    VkceWord64Slots oPtr desc.heCap ⋆
    VkceWord64Slots (visPtr + BitVec.ofNat 64 (8 * nHes)) (desc.heCap - nHes) ⋆
    VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (desc.heCap - nHes) ⋆ Eq mR
  -- Split `visPtr` into `[0..nHes)` (mutable `List Nat`) and `[nHes..heCap)` (in `StaticF`)
  have hVisSp : (VkceWord64Slots visPtr nHes ⋆
      (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0 ⋆
       VkceUvHeArrayAt pHes hes1 ⋆ VkceUvLoopSlots pLoops desc.loopCap ⋆ StaticF)) m0 := by
    have h1 : (VkceWord64Slots visPtr desc.heCap ⋆
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0 ⋆
         VkceUvPtArrayAt vPtr verts ⋆
         VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
         VkceWord64Slots oPtr desc.heCap ⋆ VkceUvHeArrayAt pHes hes1 ⋆
         VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * nHes)) (desc.heCap - nHes) ⋆
         VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR)) m0 := by
      rw [hHesLen] at hMem0; dsimp only [nHes]; fperm hMem0
    obtain ⟨m1, m2, hu, hdj, hVs, hRest⟩ := sep_iff.mp h1
    have hSp := vkce_word64Slots_split hHeCap hVs
    have h2 : ((VkceWord64Slots visPtr nHes ⋆
        VkceWord64Slots (visPtr + BitVec.ofNat 64 (8 * nHes)) (desc.heCap - nHes)) ⋆ _) m0 :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, hSp, hRest⟩
    dsimp only [StaticF]; fperm h2
  obtain ⟨mv0, mr0, huv0, hdjv0, hVisSl0, hRest0⟩ := sep_iff.mp hVisSp
  obtain ⟨vis0, hVis0Len, hVis0Arr⟩ := vkce_word64Slots_to_array hVisSl0
  have hM0 : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0 ⋆
      VkceWord64ArrayAt visPtr vis0 ⋆ VkceUvHeArrayAt pHes hes1 ⋆
      VkceUvLoopSlots pLoops desc.loopCap ⋆ StaticF) m0 := by
    have h1 : (VkceWord64ArrayAt visPtr vis0 ⋆
        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0 ⋆
         VkceUvHeArrayAt pHes hes1 ⋆ VkceUvLoopSlots pLoops desc.loopCap ⋆ StaticF)) m0 :=
      sep_iff.mpr ⟨mv0, mr0, huv0, hdjv0, hVis0Arr, hRest0⟩
    fperm h1
  clear hMem0 hVisSp hVisSl0 hRest0 hVis0Arr huv0 hdjv0
  generalize hTrEq : vkceTraceAllLoops segs hes1 desc.loopCap = trRes at hPostOk hPostNone
  have hPostOkH : VkceArr2Hold _ := ⟨hPostOk⟩; clear hPostOk
  have hPostNoneH : VkceArr2Hold _ := ⟨hPostNone⟩; clear hPostNone
  have lVis0 := (vkce_arr_scr_load (fperm% hM0 : (VkceUvArrScratchHdrAt pScr _ _ _ _ _ _ _ _ ⋆
    _) m0)).2.2.2.2.2.2.2.2
  have hM0H : VkceArr2Hold _ := ⟨hM0⟩; clear hM0
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lVis0
    fsteps_nogrp; ftactic =>
      -- Loop 4: zero `vis[0..nHes)`
      apply vkce_wp_while_nat (ts := [i64])
        (I := fun (hBv, ()) mz =>
          hBv.toNat ≤ nHes ∧
          ∃ vis : List Nat, vis.length = nHes ∧
            (∀ k, k < hBv.toNat → vis.getD k 0 = 0) ∧
            (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0 ⋆
             VkceWord64ArrayAt visPtr vis ⋆ VkceUvHeArrayAt pHes hes1 ⋆
             VkceUvLoopSlots pLoops desc.loopCap ⋆ StaticF) mz)
        (V := fun (hBv, ()) _ => nHes - hBv.toNat)
      · refine ⟨by simp [Arg.val], vis0, hVis0Len, fun _ h => by simp [Arg.val] at h, hM0H.val⟩
      · rintro _Jz ⟨hBv, ⟨⟩⟩ mz ⟨hhLe, vis, hVLen, hZero, hMemZ⟩ ihZ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hhLt : hBv.toNat < nHes := by rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
              have hMemV : (VkceWord64ArrayAt visPtr vis ⋆
                  (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0 ⋆
                   VkceUvHeArrayAt pHes hes1 ⋆ VkceUvLoopSlots pLoops desc.loopCap ⋆
                     StaticF)) mz := by fperm hMemZ
              obtain ⟨hSt0, hMemZ1⟩ := vkce_word64Array_store hMemV (k := hBv.toNat) (v :=
                0) (by omega) (by decide)
              rw [← vkce_bv64_mul_off visPtr hBv 8] at hSt0 hMemZ1
              have hMemZ1' : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0
                pad0 ⋆
                  VkceWord64ArrayAt visPtr (vis.set hBv.toNat 0) ⋆ VkceUvHeArrayAt pHes hes1 ⋆
                  VkceUvLoopSlots pLoops desc.loopCap ⋆ StaticF)
                  (storeMem mz i64 (visPtr + hBv * 8#64) 0#64) := by fperm hMemZ1
              have hMZ1H : VkceArr2Hold _ := ⟨hMemZ1'⟩; clear hMemZ hMemV hMemZ1 hMemZ1'
              sym =>
                fsteps_nogrp; ftactic => apply vkce_wp_store64 hSt0
                fsteps_nogrp; ftactic =>
                  have hh1 : (hBv + (1 : BitVec 64)).toNat = hBv.toNat + 1 :=
                    vkce_bv64_add1_toNat (x := hBv) (by omega)
                  refine ⟨⟨by rw [hh1]; omega, vis.set hBv.toNat 0, by simp [hVLen], ?_, hMZ1H.val⟩,
                    by rw [hh1]; omega⟩
                  intro k hk; rw [hh1] at hk
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hVLen]; omega),
                    Option.getD_some]
                  by_cases heq : k = hBv.toNat
                  · subst heq; rw [List.getElem_set_self]
                  · rw [List.getElem_set_ne (Ne.symm heq)]
                    have h := hZero k (by omega)
                    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                      Option.getD_some] at h
          · ftactic =>
              have hhEq : hBv.toNat = nHes := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
              have hDescZ := vkce_arr_desc_frame (fperm% hMemZ : (_ ⋆ Eq mR) mz) hDescRo
              have hLpCapLt : desc.loopCap < 2 ^ 64 := hDescZ.2.2.2.1
              have lLpCap := hDescZ.2.2.2.2.2.2.2
              have hMZ0 : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0
                pad0 ⋆
                  VkceWord64ArrayAt visPtr vis ⋆ VkceUvHeArrayAt pHes hes1 ⋆
                  VkceUvLoopArrayAt pLoops [] ⋆
                  VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * 0)) (desc.loopCap - 0) ⋆
                    StaticF) mz := by
                simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, VkceUvLoopArrayAt]
                fperm hMemZ
              have hMZ0H : VkceArr2Hold _ := ⟨hMZ0⟩; clear hMemZ hMZ0
              sym =>
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lLpCap
                fsteps_nogrp; ftactic =>
                  -- Loop 5: trace all closed loops
                  apply vkce_wp_while_nat (ts := [i64, i64])
                    (I := fun (hBv, nlBv, ()) mL =>
                      hBv.toNat ≤ nHes ∧
                      ∃ (visL : List Nat) (visB : List Bool) (hesL : List VkceUvHeModel) (loops :
                        List VkceUvLoopModel),
                        visL.length = nHes ∧ visB.length = nHes ∧ hesL.length = nHes ∧
                        loops.length = nlBv.toNat ∧ loops.length ≤ desc.loopCap ∧
                        (∀ k, k < nHes → visL.getD k 0 = if visB.getD k true then 1 else 0) ∧
                        (∀ k, (hk : k < hesL.length) →
                          hesL[k].v0 < verts.length ∧ hesL[k].v1 < verts.length ∧
                            hesL[k].twin < hesL.length ∧
                          hesL[k].next < hesL.length ∧ hesL[k].prev < hesL.length ∧
                          hesL[k].segId < segs.length ∧ hesL[k].dirSense ≤ 1) ∧
                        vkceTraceAllLoops.go segs desc.loopCap nHes (nHes -
                          hBv.toNat) hBv.toNat visB hesL loops = trRes ∧
                        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes nL0 pad0
                          ⋆
                         VkceWord64ArrayAt visPtr visL ⋆ VkceUvHeArrayAt pHes hesL ⋆
                         VkceUvLoopArrayAt pLoops loops ⋆
                         VkceUvLoopSlots (pLoops +
                           BitVec.ofNat 64 (48 * loops.length)) (desc.loopCap - loops.length) ⋆
                         StaticF) mL)
                    (V := fun (hBv, _, ()) _ => nHes - hBv.toNat)
                  · dsimp only [vals, Arg.val]
                    have h0N : (0 : BitVec 64).toNat = 0 := rfl
                    refine ⟨by rw [h0N]; omega, vis, List.replicate nHes false, hes1, [], hVLen,
                      by simp, hHesLen, by rw [h0N]; rfl, by simp, ?_, hBas1, ?_, hMZ0H.val⟩
                    · intro k hk; rw [hZero k (by rw [hhEq]; exact hk)]
                      rw [List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hk),
                          Option.getD_some, List.getElem_replicate]
                      rfl
                    · rw [h0N, Nat.sub_zero]
                      unfold vkceTraceAllLoops at hTrEq; rw [hHesLen] at hTrEq; exact hTrEq
                  · rintro _Jl ⟨hBv, nlBv, ⟨⟩⟩ mL ⟨hhLe, visL, visB, hesL, loops, hVLLen, hVBLen,
                      hHLLen,
                      hLpsLen, hLpsLe, hVisEq, hBasL, hGoL, hMemL⟩ ihL
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hhLt : hBv.toNat < nHes := by
                            rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
                          have hFuelL : nHes - hBv.toNat = (nHes - (hBv.toNat + 1)) + 1 := by omega
                          rw [hFuelL] at hGoL; unfold vkceTraceAllLoops.go at hGoL
                          have hLoadVh :=
                            vkce_word64Array_load (fperm% hMemL : (VkceWord64ArrayAt visPtr visL ⋆
                              _) mL) (k := hBv.toNat) (by omega)
                          rw [← vkce_bv64_mul_off visPtr hBv 8] at hLoadVh
                          have hMemLH : VkceArr2Hold _ := ⟨hMemL⟩; clear hMemL
                          apply wp_join_group (ts := [i64])
                            (P := fun (nl', ()) mIf =>
                              ∃ (visL' : List Nat) (visB' : List Bool) (hesL' : List VkceUvHeModel)
                                (loops' : List VkceUvLoopModel),
                                visL'.length = nHes ∧ visB'.length = nHes ∧ hesL'.length = nHes ∧
                                loops'.length = nl'.toNat ∧ loops'.length ≤ desc.loopCap ∧
                                (∀ k, k < nHes →
                                  visL'.getD k 0 = if visB'.getD k true then 1 else 0) ∧
                                (∀ k, (hk : k < hesL'.length) →
                                  hesL'[k].v0 < verts.length ∧ hesL'[k].v1 < verts.length ∧
                                    hesL'[k].twin < hesL'.length ∧
                                  hesL'[k].next < hesL'.length ∧ hesL'[k].prev < hesL'.length ∧
                                  hesL'[k].segId < segs.length ∧ hesL'[k].dirSense ≤ 1) ∧
                                vkceTraceAllLoops.go segs desc.loopCap nHes (nHes - (hBv.toNat +
                                  1)) (hBv.toNat + 1) visB' hesL' loops' = trRes ∧
                                (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length nHes
                                  nL0 pad0 ⋆
                                 VkceWord64ArrayAt visPtr visL' ⋆ VkceUvHeArrayAt pHes hesL' ⋆
                                 VkceUvLoopArrayAt pLoops loops' ⋆
                                 VkceUvLoopSlots (pLoops +
                                   BitVec.ofNat 64 (48 * loops'.length)) (desc.loopCap -
                                     loops'.length) ⋆
                                 StaticF) mIf)
                          · rintro _ ⟨nl', ⟨⟩⟩ mIf ⟨vL', vB', hL', lps', r1, r2, r3, r4, r5, r6, r7,
                              r8, r9⟩
                            sym =>
                              fsteps_nogrp; ftactic =>
                                have hh1 : (hBv + (1 : BitVec 64)).toNat = hBv.toNat + 1 :=
                                  vkce_bv64_add1_toNat (x := hBv) (by omega)
                                refine ⟨⟨by rw [hh1]; omega, vL', vB', hL', lps', r1, r2, r3, r4,
                                  r5, r6, r7,
                                  by rw [hh1]; exact r8, r9⟩, by rw [hh1]; omega⟩
                          · intro _Jif _hJif; sym =>
                              fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadVh.2
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i hV0B
                                  have hV0 : visL[hBv.toNat]'(by omega) = 0 := by
                                    have := congrArg BitVec.toNat hV0B;
                                      rw [vkce_bv64_ofNat_toNat hLoadVh.1] at this; exact this
                                  have hVBFalse : visB.getD hBv.toNat true = false := by
                                    have hEq := hVisEq hBv.toNat hhLt
                                    rw [List.getD_eq_getElem?_getD,
                                      List.getElem?_eq_getElem (by omega), Option.getD_some,
                                        hV0] at hEq
                                    cases hv : visB.getD hBv.toNat true
                                    · rfl
                                    · rw [hv] at hEq; simp at hEq
                                  rw [hVBFalse] at hGoL
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hGoL
                                  have hGeCap : desc.loopCap ≤ nlBv.toNat := by
                                    rw [Nat.mod_eq_of_lt hLpCapLt] at hc; omega
                                  have hNotLt : ¬ loops.length < desc.loopCap := by omega
                                  rw [ite_eq_right hNotLt] at hGoL
                                  exact hPostNoneH.val hGoL.symm mL verts.length nHes nL0
                                    (vkce_arr_trace_pack_fail hRmR hVertsLe hHeCap
                                      hVLLen hHLLen hLpsLe hMemLH.val)
                              · ftactic =>
                                  rename_i hV0B
                                  have hV0 : visL[hBv.toNat]'(by omega) = 0 := by
                                    have := congrArg BitVec.toNat hV0B;
                                      rw [vkce_bv64_ofNat_toNat hLoadVh.1] at this; exact this
                                  have hVBFalse : visB.getD hBv.toNat true = false := by
                                    have hEq := hVisEq hBv.toNat hhLt
                                    rw [List.getD_eq_getElem?_getD,
                                      List.getElem?_eq_getElem (by omega), Option.getD_some,
                                        hV0] at hEq
                                    cases hv : visB.getD hBv.toNat true
                                    · rfl
                                    · rw [hv] at hEq; simp at hEq
                                  rw [hVBFalse] at hGoL
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hGoL
                                  have hLtCap : loops.length < desc.loopCap := by
                                    rw [Nat.mod_eq_of_lt hLpCapLt] at hc; omega
                                  rw [ite_eq_left hLtCap] at hGoL
                                  -- Unpack 1 `VkceUvLoopSlots` at `pLoops + 48 * nlBv.toNat`
                                  let lpBase := pLoops + nlBv * 48#64
                                  have hLpOff : pLoops + BitVec.ofNat 64 (48 * loops.length) =
                                    lpBase := by
                                    dsimp only [lpBase]; rw [hLpsLen, vkce_bv64_mul_off]
                                  have hRemEq : desc.loopCap - loops.length = (desc.loopCap -
                                    (loops.length + 1)) + 1 := by omega
                                  have hUnpLp : (VkceWord64Slots lpBase 6 ⋆
                                      VkceUvLoopSlots (pLoops +
                                        BitVec.ofNat 64 (48 * (loops.length + 1))) (desc.loopCap -
                                          (loops.length + 1)) ⋆
                                      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length
                                        nHes nL0 pad0 ⋆
                                      VkceWord64ArrayAt visPtr visL ⋆ VkceUvHeArrayAt pHes hesL ⋆
                                      VkceUvLoopArrayAt pLoops loops ⋆ StaticF) mL := by
                                    have h1 : (VkceUvLoopSlots (pLoops +
                                      BitVec.ofNat 64 (48 * loops.length)) ((desc.loopCap -
                                        (loops.length + 1)) + 1) ⋆
                                        (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr
                                          verts.length nHes nL0 pad0 ⋆
                                         VkceWord64ArrayAt visPtr visL ⋆ VkceUvHeArrayAt pHes hesL ⋆
                                         VkceUvLoopArrayAt pLoops loops ⋆ StaticF)) mL := by
                                      rw [← hRemEq]; have := hMemLH.val; fperm this
                                    unfold VkceUvLoopSlots at h1
                                    rw [BitVec.add_assoc, ← BitVec.ofNat_add (n := 64),
                                      show 48 * loops.length + 48 = 48 * (loops.length + 1)
                                        by omega, hLpOff] at h1; fperm h1
                                  obtain ⟨lw0, lw1, lw2, lw3, lw4, lw5, hCellsLp⟩ :=
                                    vkce_arr_unpack_word64_6 (fperm% hUnpLp : (VkceWord64Slots
                                      lpBase 6 ⋆ _) mL)
                                  obtain ⟨oFhe, sFhe⟩ :=
                                    store_cell64 hBv (fperm% hCellsLp : (cell64 lpBase _ ⋆ _) mL)
                                  obtain ⟨oAlo, sAlo⟩ :=
                                    store_cell64 0#64 (fperm% sFhe : (cell64 (lpBase + 16#64) _ ⋆
                                      _) _)
                                  have hAdd16_8 : lpBase + 16#64 + 8#64 = lpBase + 24#64 :=
                                    BitVec.add_assoc ..
                                  obtain ⟨oAhi, sAhi⟩ :=
                                    store_cell64 0#64 (fperm% sAlo : (cell64 (lpBase + 24#64) _ ⋆
                                      _) _)
                                  have hI128Zero : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
                                      ((cell64 (lpBase + 16#64) 0#64 ⋆
                                        cell64 (lpBase + 24#64) 0#64) ⋆ P) mz →
                                      (VkceI128At (lpBase + 16#64) (vkabI128OfInt 0) ⋆ P) mz := by
                                    intro P mz hz; obtain ⟨ma, mb, hu, hdj, hA, hB⟩ := sep_iff.mp hz
                                    refine sep_iff.mpr ⟨ma, mb, hu, hdj, ?_, hB⟩
                                    exact ⟨by decide, ⟨by decide, by decide⟩, by
                                      rw [hAdd16_8];
                                      simpa [vkabI128OfInt] using hA⟩
                                  have hMPreW := hI128Zero (fperm% sAhi)
                                  have hMPreW' :=
                                    (fperm% hMPreW : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr
                                      visPtr verts.length nHes nL0 pad0 ⋆
                                      VkceWord64ArrayAt visPtr visL ⋆ VkceUvHeArrayAt pHes hesL ⋆
                                      VkceI128At (lpBase + 16#64) (vkabI128OfInt 0) ⋆
                                      cell64 lpBase hBv ⋆ cell64 (lpBase + 8#64) lw1 ⋆
                                      cell64 (lpBase + 32#64) lw4 ⋆ cell64 (lpBase + 40#64) lw5 ⋆
                                      VkceUvLoopArrayAt pLoops loops ⋆
                                      VkceUvLoopSlots (pLoops +
                                        BitVec.ofNat 64 (48 * (loops.length + 1))) (desc.loopCap -
                                          (loops.length + 1)) ⋆
                                      StaticF) _)
                                  have hMPreWH : VkceArr2Hold _ := ⟨hMPreW'⟩
                                  clear hUnpLp hCellsLp sFhe sAlo sAhi hMPreW hMPreW'
                                  sym =>
                                    fsteps_nogrp; ftactic => apply vkce_wp_store64 oFhe
                                    fsteps_nogrp; ftactic => apply vkce_wp_store64 oAlo
                                    fsteps_nogrp; ftactic => apply vkce_wp_store64 oAhi
                                    fsteps_nogrp; ftactic =>
                                      let FrameOne : Mem 64 → Prop :=
                                        VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr
                                          verts.length nHes nL0 pad0 ⋆
                                        VkceUvLoopSlots (pLoops +
                                          BitVec.ofNat 64 (48 * (loops.length + 1))) (desc.loopCap -
                                            (loops.length + 1)) ⋆
                                        VkceUvPtArrayAt vPtr verts ⋆
                                        VkceUvPtSlots (vPtr +
                                          BitVec.ofNat 64 (16 * verts.length)) (vCap -
                                            verts.length) ⋆
                                        VkceWord64Slots oPtr desc.heCap ⋆
                                        VkceWord64Slots (visPtr +
                                          BitVec.ofNat 64 (8 * nHes)) (desc.heCap - nHes) ⋆
                                        VkceUvHeSlots (pHes +
                                          BitVec.ofNat 64 (64 * nHes)) (desc.heCap - nHes)
                                      apply vkce_arr_trace_one_loop_wp (Frame := FrameOne)
                                        hMulHi hAdd128 hSegsRo hSegsMax hLpCapLt hhLt hVLLen hVBLen
                                          hHLLen hLpsLen hLtCap
                                        hSegsUv hVisEq hBasL (by
                                          dsimp only [FrameOne, StaticF];
                                          have := hMPreWH.val; fperm this)
                                      intro visW visBW hesW newLp mEnd hVWLen hVBWLen hHWLen hVisWEq
                                        hBasW hTrEnd hMemEnd
                                      rw [hTrEnd] at hGoL; dsimp only at hGoL
                                      apply _hJif
                                      have hnl1 : (nlBv + 1#64).toNat = nlBv.toNat + 1 :=
                                        vkce_bv64_add1_toNat (x := nlBv) (by omega)
                                      refine ⟨visW, visBW, hesW, loops ++ [newLp], hVWLen, hVBWLen,
                                        hHWLen, by simp [hLpsLen, hnl1], by simp; omega,
                                        hVisWEq, hBasW, hGoL, ?_⟩
                                      have hLenEq : (loops ++ [newLp]).length = loops.length + 1 :=
                                        by simp
                                      rw [hLenEq]; dsimp only [FrameOne, StaticF] at hMemEnd ⊢
                                      fperm hMemEnd
                              · ftactic =>
                                  have hVNe0 : visL[hBv.toNat]'(by omega) ≠ 0 := fun h0 =>
                                    hc (by rw [h0]; rfl)
                                  have hVBTrue : visB.getD hBv.toNat true = true := by
                                    have hEq := hVisEq hBv.toNat hhLt
                                    rw [List.getD_eq_getElem?_getD,
                                      List.getElem?_eq_getElem (by omega), Option.getD_some] at hEq
                                    cases hv : visB.getD hBv.toNat true
                                    · rw [hv] at hEq; simp at hEq; exact absurd hEq hVNe0
                                    · rfl
                                  rw [hVBTrue] at hGoL; simp only [↓reduceIte] at hGoL
                                  exact ⟨visL, visB, hesL, loops, hVLLen, hVBLen, hHLLen, hLpsLen,
                                    hLpsLe, hVisEq, hBasL, hGoL, hMemLH.val⟩
                      · ftactic =>
                          have hhEq : hBv.toNat = nHes := by
                            rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                          rw [hhEq, Nat.sub_self] at hGoL; unfold vkceTraceAllLoops.go at hGoL
                          obtain ⟨oNl, sNl⟩ := vkce_arr_scr_store_nl (nL' := loops.length)
                            (by omega)
                            (fperm% hMemL : (VkceUvArrScratchHdrAt pScr _ _ _ _ _ _ _ _ ⋆ _) mL)
                          rw [show BitVec.ofNat 64 loops.length = nlBv from by
                            rw [hLpsLen]; exact BitVec.eq_of_toNat_eq (by simp)] at sNl
                          have hFinalQ := hPostOkH.val hesL loops hGoL.symm _
                            (vkce_arr_trace_pack_ok hRmR hHeCap hVLLen hHLLen (by fperm sNl))
                          clear hMemL sNl
                          sym =>
                            fsteps_nogrp; ftactic => apply vkce_wp_store64 oNl
                            fsteps_nogrp

/-! ## 4. Loop 1/2 Helpers & Function `11`: `brep_vkce_arrange_uv_2d` WP Proof -/

public theorem vkce_arr_collapse_init {pScr vPtr oPtr visPtr pHes pLoops : BitVec 64}
    {vCap heCap loopCap nV nH nL pad : Nat} {R : Mem 64 → Prop} {mR mx : Mem 64}
    {verts : List VkceUvPtModel} {hes : List VkceUvHeModel}
    (hRmR : R mR) (hVL : verts.length ≤ vCap) (hHL : hes.length ≤ heCap)
    (hm : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆
      VkceUvPtArrayAt vPtr verts ⋆
      VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
      VkceWord64Slots oPtr heCap ⋆ VkceWord64Slots visPtr heCap ⋆
      VkceUvHeArrayAt pHes hes ⋆
      VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes.length)) (heCap - hes.length) ⋆
      VkceUvLoopSlots pLoops loopCap ⋆ Eq mR) mx) :
    (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆
     VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr heCap ⋆
     VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes heCap ⋆
     VkceUvLoopSlots pLoops loopCap ⋆ R) mx := by
  have hPt : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
      (VkceUvPtArrayAt vPtr verts ⋆
        VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆ P) mz →
      (VkceUvPtSlots vPtr vCap ⋆ P) mz := by
    intro P mz hz
    have h1 : (VkceUvPtArrayAt vPtr verts ⋆
      (VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
        P)) mz := by fperm hz
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp h1
    have h2 : ((VkceUvPtSlots vPtr verts.length ⋆
      VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length)) ⋆ P) mz :=
        by
      have := sep_iff.mpr ⟨m1, m2, hu, hdj, vkce_ptArray_to_slots hA, hB⟩; fperm this
    obtain ⟨m3, m4, hu3, hdj3, hJ, hP⟩ := sep_iff.mp h2
    exact sep_iff.mpr ⟨m3, m4, hu3, hdj3, vkce_ptSlots_join hVL hJ, hP⟩
  have hHe : ∀ {P : Mem 64 → Prop} {mz : Mem 64},
      (VkceUvHeArrayAt pHes hes ⋆
        VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes.length)) (heCap - hes.length) ⋆ P) mz →
      (VkceUvHeSlots pHes heCap ⋆ P) mz := by
    intro P mz hz
    have h1 : (VkceUvHeArrayAt pHes hes ⋆
      (VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes.length)) (heCap - hes.length) ⋆ P)) mz := by
        fperm hz
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp h1
    have h2 : ((VkceUvHeSlots pHes hes.length ⋆
      VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes.length)) (heCap - hes.length)) ⋆ P) mz := by
      have := sep_iff.mpr ⟨m1, m2, hu, hdj, vkce_heArray_to_slots hA, hB⟩; fperm this
    obtain ⟨m3, m4, hu3, hdj3, hJ, hP⟩ := sep_iff.mp h2
    exact sep_iff.mpr ⟨m3, m4, hu3, hdj3, vkce_heSlots_join hHL hJ, hP⟩
  have s1 := hPt (fperm% hm)
  have s2 := hHe (fperm% s1)
  have s3 : (Eq mR ⋆ (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆
      VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr heCap ⋆
      VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes heCap ⋆
      VkceUvLoopSlots pLoops loopCap)) mx := by fperm s2
  obtain ⟨m1, m2, hu, hdj, rfl, hRest⟩ := sep_iff.mp s3
  have s4 := sep_iff.mpr ⟨mR, m2, hu, hdj, hRmR, hRest⟩; fperm s4

public theorem vkce_arr_collapse_raw {pScr vPtr oPtr visPtr pHes pLoops : BitVec 64}
    {vCap heCap loopCap nV nH nL pad : Nat} {R : Mem 64 → Prop} {mR mx : Mem 64}
    (hRmR : R mR)
    (hm : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆
      VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr heCap ⋆
      VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes heCap ⋆
      VkceUvLoopSlots pLoops loopCap ⋆ Eq mR) mx) :
    (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆
     VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr heCap ⋆
     VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes heCap ⋆
     VkceUvLoopSlots pLoops loopCap ⋆ R) mx := by
  have s1 : (Eq mR ⋆ (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV nH nL pad ⋆
      VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr heCap ⋆
      VkceWord64Slots visPtr heCap ⋆ VkceUvHeSlots pHes heCap ⋆
      VkceUvLoopSlots pLoops loopCap)) mx := by fperm hm
  obtain ⟨m1, m2, hu, hdj, rfl, hRest⟩ := sep_iff.mp s1
  have s2 := sep_iff.mpr ⟨mR, m2, hu, hdj, hRmR, hRest⟩; fperm s2

public theorem vkce_arr_append_pt {vPtr : BitVec 64} {verts : List VkceUvPtModel} {vCap : Nat}
    {u v : Int} {P : Mem 64 → Prop} {m : Mem 64}
    (hLt : verts.length < vCap) (hu : vkceInI64 u) (hv : vkceInI64 v)
    (h : (VkceUvPtArrayAt vPtr verts ⋆
      VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆ P) m) :
    let q := vPtr + BitVec.ofNat 64 (16 * verts.length)
    storeOk m i64 q ∧
    storeOk (storeMem m i64 q (BitVec.ofInt 64 u)) i64 (q + 8#64) ∧
    (VkceUvPtArrayAt vPtr (verts ++ [⟨u, v⟩]) ⋆
      VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * (verts.length + 1))) (vCap - (verts.length + 1)) ⋆
        P)
      (storeMem (storeMem m i64 q (BitVec.ofInt 64 u)) i64 (q + 8#64) (BitVec.ofInt 64 v)) := by
  have hRem : vCap - verts.length = (vCap - (verts.length + 1)) + 1 := by omega
  have h1 : (VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) ((vCap - (verts.length +
    1)) + 1) ⋆
      (VkceUvPtArrayAt vPtr verts ⋆ P)) m := by rw [← hRem]; fperm h
  unfold VkceUvPtSlots at h1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add (n := 64),
    show 16 * verts.length + 16 = 16 * (verts.length + 1) by omega] at h1
  let q := vPtr + BitVec.ofNat 64 (16 * verts.length)
  obtain ⟨w0, w1, hCells⟩ := vkce_arr_unpack_word64_2 (fperm% h1 : (VkceWord64Slots q 2 ⋆ _) m)
  obtain ⟨o0, s0⟩ := store_cell64 (BitVec.ofInt 64 u) (fperm% hCells : (cell64 q _ ⋆ _) m)
  obtain ⟨o1, s1⟩ := store_cell64 (BitVec.ofInt 64 v) (fperm% s0 : (cell64 (q + 8#64) _ ⋆ _) _)
  refine ⟨o0, o1, ?_⟩
  obtain ⟨ma, mb, hua, hdja, hC, hR⟩ := sep_iff.mp (fperm% s1 :
    ((cell64 q (BitVec.ofInt 64 u) ⋆ cell64 (q + 8#64) (BitVec.ofInt 64 v)) ⋆
     (VkceUvPtArrayAt vPtr verts ⋆
      VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * (verts.length + 1))) (vCap - (verts.length + 1)) ⋆
        P)) _)
  have hPtAt : VkceUvPtAt (vPtr + BitVec.ofNat 64 (16 * verts.length)) ⟨u, v⟩ ma := ⟨hu, hv, hC⟩
  have h3 := sep_iff.mpr ⟨ma, mb, hua, hdja, hPtAt, hR⟩
  obtain ⟨mc, md, huc, hdjc, hAp, hRest⟩ := sep_iff.mp (fperm% h3 :
    ((VkceUvPtArrayAt vPtr verts ⋆ VkceUvPtAt (vPtr + BitVec.ofNat 64 (16 * verts.length)) ⟨u, v⟩) ⋆
     (VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * (verts.length + 1))) (vCap - (verts.length + 1)) ⋆
       P)) _)
  have hFin := sep_iff.mpr ⟨mc, md, huc, hdjc, vkce_ptArray_append hAp, hRest⟩
  fperm hFin
#assert_std3 vkce_word64Slots_split
#assert_std3 vkce_word64Slots_join
#assert_std3 vkce_heSlots_join
#assert_std3 vkce_ptSlots_join
#assert_std3 vkce_ptArray_to_slots
#assert_std3 vkce_ptArray_load
#assert_std3 vkce_findVert_of_all_ne
#assert_std3 vkce_findVert_of_first_eq
#assert_std3 vkce_linkAllVerts_preserves_bounds
#assert_std3 vkce_arr_seg_frame
#assert_std3 vkce_arr_desc_frame
#assert_std3 vkce_arr_scr_load
#assert_std3 vkce_arr_scr_store_nv
#assert_std3 vkce_arr_scr_store_nh
#assert_std3 vkce_arr_write_he_pair_wp
#assert_std3 vkce_arr_trace_all_loops_wp
#assert_std3 vkce_arr_collapse_init
#assert_std3 vkce_arr_collapse_raw
#assert_std3 vkce_arr_append_pt
end LeanQbe.T.Examples.BRep.Proofs
