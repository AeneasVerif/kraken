/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolGradWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolClassWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolJetWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolFastWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCadWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolShellWp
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
# FrameCalc V2.10 StepV3 Packer & Top-Level Orchestrator WP Proofs (`23`–`25`)
  (`BRep/Proofs/VKernelAnalyticBoolPackWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proofs for:
23. `vkab_pack_step_v3_geom_wp`
24. `vkab_pack_step_v3_desc_wp`
25. `vkab_run_analytic_bool_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Writable Slot Array Store & Framing Helpers -/

private theorem vkab_w64_store_at {base : BitVec 64} {n idx : Nat} (hidx : idx < n)
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabWord64Slots base n ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * idx)) ∧
    (VkabWord64Slots base n ⋆ R) (storeMem m i64 (base + BitVec.ofNat 64 (8 * idx)) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_word64Slots_append, vkab_word64Slots_append] at hm
  obtain ⟨st, hm'⟩ := vkab_word64Slots_one_store v
    (fperm% hm : (VkabWord64Slots (base + BitVec.ofNat 64 (8 * idx)) 1 ⋆ _) m)
  refine ⟨st, ?_⟩
  have h1 := vkab_word64Slots_of_cell64 hm'
  rw [hn, vkab_word64Slots_append, vkab_word64Slots_append]; fperm h1

private theorem vkab_array64_store {base : BitVec 64} {ws : List (BitVec 64)}
    {i : Nat} (hi : i < ws.length) (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base ws ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * i)) ∧
    (array64 base (ws.set i v) ⋆ R) (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) v) := by
  have hsp : ws = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by
    calc ws = ws.take i ++ ws.drop i := (List.take_append_drop i ws).symm
      _ = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  have hset : ws.set i v = ws.take i ++ (v :: ws.drop (i + 1)) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hi]
  rw [hsp, vkab_array64_append, List.length_take_of_le (by omega)] at hm
  simp only [array64] at hm
  obtain ⟨hst, hm'⟩ := store_cell64 v
    (fperm% hm : (cell64 (base + BitVec.ofNat 64 (8 * i)) (ws[i]'hi) ⋆ _) m)
  refine ⟨hst, ?_⟩
  rw [hset, vkab_array64_append, List.length_take_of_le (by omega)]
  simp only [array64]; fperm hm'

private theorem vkab_w64_store2_at {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (v0 v1 : BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabWord64Slots base (2 * n) ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 16#64
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    ((VkabWord64Slots base (2 * n) ⋆ P) ⋆ Eq mR) m1 ∧
    (VkabWord64Slots base (2 * n) ⋆ (P ⋆ Eq mR)) m2 := by
  have hOff := vkab_bv64_mul_off base i 16
  obtain ⟨s0, hm1⟩ := vkab_w64_store_at (idx := 2 * i.toNat) (by omega) v0 hm
  obtain ⟨s1, hm2⟩ := vkab_w64_store_at (idx := 2 * i.toNat + 1) (by omega) v1 hm1
  have ha0 : base + BitVec.ofNat 64 (8 * (2 * i.toNat)) = base + i * 16#64 := by
    rw [hOff, show 8 * (2 * i.toNat) = 16 * i.toNat by omega]
  have ha1 : base + BitVec.ofNat 64 (8 * (2 * i.toNat + 1)) = base + i * 16#64 + 8#64 := by
    rw [hOff, BitVec.add_assoc]; congr 1; wnf_omega
  rw [ha0] at s0 hm1 s1 hm2; rw [ha1] at s1 hm2
  exact ⟨s0, s1, by fperm hm1, hm2⟩

private theorem vkab_w64_store4_at {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (v0 v1 v2 v3 : BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabWord64Slots base (4 * n) ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 32#64
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2
    let m4 := storeMem m3 i64 (p + 24#64) v3
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧
    ((VkabWord64Slots base (4 * n) ⋆ P) ⋆ Eq mR) m1 ∧
    ((VkabWord64Slots base (4 * n) ⋆ P) ⋆ Eq mR) m2 ∧
    ((VkabWord64Slots base (4 * n) ⋆ P) ⋆ Eq mR) m3 ∧
    (VkabWord64Slots base (4 * n) ⋆ (P ⋆ Eq mR)) m4 := by
  have hOff := vkab_bv64_mul_off base i 32
  obtain ⟨s0, hm1⟩ := vkab_w64_store_at (idx := 4 * i.toNat) (by omega) v0 hm
  obtain ⟨s1, hm2⟩ := vkab_w64_store_at (idx := 4 * i.toNat + 1) (by omega) v1 hm1
  obtain ⟨s2, hm3⟩ := vkab_w64_store_at (idx := 4 * i.toNat + 2) (by omega) v2 hm2
  obtain ⟨s3, hm4⟩ := vkab_w64_store_at (idx := 4 * i.toNat + 3) (by omega) v3 hm3
  have ha0 : base + BitVec.ofNat 64 (8 * (4 * i.toNat)) = base + i * 32#64 := by
    rw [hOff, show 8 * (4 * i.toNat) = 32 * i.toNat by omega]
  have ha1 : base + BitVec.ofNat 64 (8 * (4 * i.toNat + 1)) = base + i * 32#64 + 8#64 := by
    rw [hOff, BitVec.add_assoc]; congr 1; wnf_omega
  have ha2 : base + BitVec.ofNat 64 (8 * (4 * i.toNat + 2)) = base + i * 32#64 + 16#64 := by
    rw [hOff, BitVec.add_assoc]; congr 1; wnf_omega
  have ha3 : base + BitVec.ofNat 64 (8 * (4 * i.toNat + 3)) = base + i * 32#64 + 24#64 := by
    rw [hOff, BitVec.add_assoc]; congr 1; wnf_omega
  rw [ha0] at s0 hm1 s1 hm2 s2 hm3 s3 hm4
  rw [ha1] at s1 hm2 s2 hm3 s3 hm4
  rw [ha2] at s2 hm3 s3 hm4; rw [ha3] at s3 hm4
  exact ⟨s0, s1, s2, s3, by fperm hm1, by fperm hm2, by fperm hm3, hm4⟩

private theorem vkab_pcurveSlots_append (base : BitVec 64) (a b : Nat) :
    VkabStepPcurveSlots base (a + b) =
      (VkabStepPcurveSlots base a ⋆
       VkabStepPcurveSlots (base + BitVec.ofNat 64 (32 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabStepPcurveSlots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabStepPcurveSlots]; rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * k) =
        base + BitVec.ofNat 64 (32 * (k + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_pcurveSlots_store32 {base : BitVec 64} {n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 6) (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabStepPcurveSlots base n ⋆ R) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 (4 * fld)) ∧
    (VkabStepPcurveSlots base n ⋆ R)
      (storeMem m i32 (base + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 (4 * fld)) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_pcurveSlots_append, vkab_pcurveSlots_append] at hm
  simp only [VkabStepPcurveSlots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w32, w64, hw6, hSlot⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabStepPcurveSlot (base + BitVec.ofNat 64 (32 * idx)) ⋆ _) m)
  obtain ⟨hst, hm'⟩ := vkab_array32_store (i := fld) (by omega) v
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSlot, hRest⟩) :
      (array (t := i32) (base + BitVec.ofNat 64 (32 * idx)) w32 ⋆ _) m)
  refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hPair, hRest'⟩ := sep_iff.mp
    (fperm% hm' : ((array (t := i32) (base + BitVec.ofNat 64 (32 * idx)) (w32.set fld v) ⋆
      cell64 (base + BitVec.ofNat 64 (32 * idx) + 24#64) w64) ⋆ _) _)
  have hEx : (VkabStepPcurveSlot (base + BitVec.ofNat 64 (32 * idx)) ⋆ _) _ :=
    sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨w32.set fld v, w64, by rw [List.length_set]; exact hw6, hPair⟩,
      hRest'⟩
  rw [hn, vkab_pcurveSlots_append, vkab_pcurveSlots_append]
  simp only [VkabStepPcurveSlots]; fperm hEx

private theorem vkab_pcurveSlots_store64 {base : BitVec 64} {n idx : Nat}
    (hidx : idx < n) (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabStepPcurveSlots base n ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (32 * idx) + 24#64) ∧
    (VkabStepPcurveSlots base n ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (32 * idx) + 24#64) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_pcurveSlots_append, vkab_pcurveSlots_append] at hm
  simp only [VkabStepPcurveSlots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w32, w64, hw6, hSlot⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabStepPcurveSlot (base + BitVec.ofNat 64 (32 * idx)) ⋆ _) m)
  obtain ⟨hst, hm'⟩ := store_cell64 v
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSlot, hRest⟩) :
      (cell64 (base + BitVec.ofNat 64 (32 * idx) + 24#64) w64 ⋆ _) m)
  refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hPair, hRest'⟩ := sep_iff.mp
    (fperm% hm' : ((array (t := i32) (base + BitVec.ofNat 64 (32 * idx)) w32 ⋆
      cell64 (base + BitVec.ofNat 64 (32 * idx) + 24#64) v) ⋆ _) _)
  have hEx : (VkabStepPcurveSlot (base + BitVec.ofNat 64 (32 * idx)) ⋆ _) _ :=
    sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨w32, v, hw6, hPair⟩, hRest'⟩
  rw [hn, vkab_pcurveSlots_append, vkab_pcurveSlots_append]
  simp only [VkabStepPcurveSlots]; fperm hEx

private theorem vkab_pcurve_store_all {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (v0 v1 v2 v3 v4 v5 : BitVec 32) (v6 : BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepPcurveSlots base n ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 32#64
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 16#64) v4; let m6 := storeMem m5 i32 (p + 20#64) v5
    let m7 := storeMem m6 i64 (p + 24#64) v6
    storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
    storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
    storeOk m6 i64 (p + 24#64) ∧
    ((VkabStepPcurveSlots base n ⋆ P) ⋆ Eq mR) m1 ∧
    ((VkabStepPcurveSlots base n ⋆ P) ⋆ Eq mR) m2 ∧
    ((VkabStepPcurveSlots base n ⋆ P) ⋆ Eq mR) m3 ∧
    ((VkabStepPcurveSlots base n ⋆ P) ⋆ Eq mR) m4 ∧
    ((VkabStepPcurveSlots base n ⋆ P) ⋆ Eq mR) m5 ∧
    ((VkabStepPcurveSlots base n ⋆ P) ⋆ Eq mR) m6 ∧
    (VkabStepPcurveSlots base n ⋆ (P ⋆ Eq mR)) m7 := by
  have hOff := vkab_bv64_mul_off base i 32
  obtain ⟨s0, h1⟩ := vkab_pcurveSlots_store32 hi (fld := 0) (by omega) v0 hm
  rw [show base + BitVec.ofNat 64 (32 * i.toNat) + BitVec.ofNat 64 (4 * 0) =
    base + i * 32#64 by simp [hOff]] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_pcurveSlots_store32 hi (fld := 1) (by omega) v1 h1
  obtain ⟨s2, h3⟩ := vkab_pcurveSlots_store32 hi (fld := 2) (by omega) v2 h2
  obtain ⟨s3, h4⟩ := vkab_pcurveSlots_store32 hi (fld := 3) (by omega) v3 h3
  obtain ⟨s4, h5⟩ := vkab_pcurveSlots_store32 hi (fld := 4) (by omega) v4 h4
  obtain ⟨s5, h6⟩ := vkab_pcurveSlots_store32 hi (fld := 5) (by omega) v5 h5
  obtain ⟨s6, h7⟩ := vkab_pcurveSlots_store64 hi v6 h6
  rw [← hOff] at s1 s2 s3 s4 s5 s6 h2 h3 h4 h5 h6 h7
  exact ⟨s0, s1, s2, s3, s4, s5, s6,
    by fperm h1, by fperm h2, by fperm h3, by fperm h4, by fperm h5, by fperm h6, h7⟩

private theorem vkab_edgeSlots_append (base : BitVec 64) (a b : Nat) :
    VkabStepEdgeSlots base (a + b) =
      (VkabStepEdgeSlots base a ⋆
       VkabStepEdgeSlots (base + BitVec.ofNat 64 (144 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabStepEdgeSlots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabStepEdgeSlots]; rw [ih (base + 144#64)]
    have hptr : base + 144#64 + BitVec.ofNat 64 (144 * k) =
        base + BitVec.ofNat 64 (144 * (k + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_edgeSlots_store32 {base : BitVec 64} {n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 14) (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabStepEdgeSlots base n ⋆ R) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (144 * idx) + BitVec.ofNat 64 (4 * fld)) ∧
    (VkabStepEdgeSlots base n ⋆ R)
      (storeMem m i32 (base + BitVec.ofNat 64 (144 * idx) + BitVec.ofNat 64 (4 * fld)) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_edgeSlots_append, vkab_edgeSlots_append] at hm
  simp only [VkabStepEdgeSlots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w32, w64, hw14, hw11, hSlot⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabStepEdgeSlot (base + BitVec.ofNat 64 (144 * idx)) ⋆ _) m)
  obtain ⟨hst, hm'⟩ := vkab_array32_store (i := fld) (by omega) v
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSlot, hRest⟩) :
      (array (t := i32) (base + BitVec.ofNat 64 (144 * idx)) w32 ⋆ _) m)
  refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hPair, hRest'⟩ := sep_iff.mp
    (fperm% hm' : ((array (t := i32) (base + BitVec.ofNat 64 (144 * idx)) (w32.set fld v) ⋆
      array64 (base + BitVec.ofNat 64 (144 * idx) + 56#64) w64) ⋆ _) _)
  have hEx : (VkabStepEdgeSlot (base + BitVec.ofNat 64 (144 * idx)) ⋆ _) _ :=
    sep_iff.mpr ⟨mA, mB, hu', hdj',
      ⟨w32.set fld v, w64, by rw [List.length_set]; exact hw14, hw11, hPair⟩, hRest'⟩
  rw [hn, vkab_edgeSlots_append, vkab_edgeSlots_append]
  simp only [VkabStepEdgeSlots]; fperm hEx

private theorem vkab_edgeSlots_store64 {base : BitVec 64} {n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 11) (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabStepEdgeSlots base n ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (144 * idx) + BitVec.ofNat 64 (56 + 8 * fld)) ∧
    (VkabStepEdgeSlots base n ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (144 * idx) + BitVec.ofNat 64 (56 + 8 * fld)) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_edgeSlots_append, vkab_edgeSlots_append] at hm
  simp only [VkabStepEdgeSlots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w32, w64, hw14, hw11, hSlot⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabStepEdgeSlot (base + BitVec.ofNat 64 (144 * idx)) ⋆ _) m)
  obtain ⟨hst, hm'⟩ := vkab_array64_store (i := fld) (by omega) v
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSlot, hRest⟩) :
      (array64 (base + BitVec.ofNat 64 (144 * idx) + 56#64) w64 ⋆ _) m)
  have ha : base + BitVec.ofNat 64 (144 * idx) + 56#64 + BitVec.ofNat 64 (8 * fld) =
      base + BitVec.ofNat 64 (144 * idx) + BitVec.ofNat 64 (56 + 8 * fld) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [ha] at hst hm'; refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hPair, hRest'⟩ := sep_iff.mp
    (fperm% hm' : ((array (t := i32) (base + BitVec.ofNat 64 (144 * idx)) w32 ⋆
      array64 (base + BitVec.ofNat 64 (144 * idx) + 56#64) (w64.set fld v)) ⋆ _) _)
  have hEx : (VkabStepEdgeSlot (base + BitVec.ofNat 64 (144 * idx)) ⋆ _) _ :=
    sep_iff.mpr ⟨mA, mB, hu', hdj',
      ⟨w32, w64.set fld v, hw14, by rw [List.length_set]; exact hw11, hPair⟩, hRest'⟩
  rw [hn, vkab_edgeSlots_append, vkab_edgeSlots_append]
  simp only [VkabStepEdgeSlots]; fperm hEx

private theorem vkab_edge_store_u32 {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : BitVec 32)
    {P : Mem 64 → Prop} {mR m : Mem 64} (hm : (VkabStepEdgeSlots base n ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 144#64
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 16#64) v4; let m6 := storeMem m5 i32 (p + 20#64) v5
    let m7 := storeMem m6 i32 (p + 24#64) v6; let m8 := storeMem m7 i32 (p + 28#64) v7
    let m9 := storeMem m8 i32 (p + 32#64) v8; let m10 := storeMem m9 i32 (p + 36#64) v9
    let m11 := storeMem m10 i32 (p + 40#64) v10; let m12 := storeMem m11 i32 (p + 44#64) v11
    let m13 := storeMem m12 i32 (p + 48#64) v12; let m14 := storeMem m13 i32 (p + 52#64) v13
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
     storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
     storeOk m6 i32 (p + 24#64) ∧ storeOk m7 i32 (p + 28#64) ∧ storeOk m8 i32 (p + 32#64) ∧
     storeOk m9 i32 (p + 36#64) ∧ storeOk m10 i32 (p + 40#64) ∧ storeOk m11 i32 (p + 44#64) ∧
     storeOk m12 i32 (p + 48#64) ∧ storeOk m13 i32 (p + 52#64)) ∧
    (((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m1 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m2 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m3 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m4 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m5 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m6 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m7 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m8 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m9 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m10 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m11 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m12 ∧
     (VkabStepEdgeSlots base n ⋆ (P ⋆ Eq mR)) m14) := by
  have hOff := vkab_bv64_mul_off base i 144
  obtain ⟨s0, h1⟩ := vkab_edgeSlots_store32 hi (fld := 0) (by omega) v0 hm
  rw [show base + BitVec.ofNat 64 (144 * i.toNat) + BitVec.ofNat 64 (4 * 0) =
    base + i * 144#64 by simp [hOff]] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_edgeSlots_store32 hi (fld := 1) (by omega) v1 h1
  obtain ⟨s2, h3⟩ := vkab_edgeSlots_store32 hi (fld := 2) (by omega) v2 h2
  obtain ⟨s3, h4⟩ := vkab_edgeSlots_store32 hi (fld := 3) (by omega) v3 h3
  obtain ⟨s4, h5⟩ := vkab_edgeSlots_store32 hi (fld := 4) (by omega) v4 h4
  obtain ⟨s5, h6⟩ := vkab_edgeSlots_store32 hi (fld := 5) (by omega) v5 h5
  obtain ⟨s6, h7⟩ := vkab_edgeSlots_store32 hi (fld := 6) (by omega) v6 h6
  obtain ⟨s7, h8⟩ := vkab_edgeSlots_store32 hi (fld := 7) (by omega) v7 h7
  obtain ⟨s8, h9⟩ := vkab_edgeSlots_store32 hi (fld := 8) (by omega) v8 h8
  obtain ⟨s9, h10⟩ := vkab_edgeSlots_store32 hi (fld := 9) (by omega) v9 h9
  obtain ⟨s10, h11⟩ := vkab_edgeSlots_store32 hi (fld := 10) (by omega) v10 h10
  obtain ⟨s11, h12⟩ := vkab_edgeSlots_store32 hi (fld := 11) (by omega) v11 h11
  obtain ⟨s12, h13⟩ := vkab_edgeSlots_store32 hi (fld := 12) (by omega) v12 h12
  obtain ⟨s13, h14⟩ := vkab_edgeSlots_store32 hi (fld := 13) (by omega) v13 h13
  rw [← hOff] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
  rw [← hOff] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩,
    ⟨by fperm h1, by fperm h2, by fperm h3, by fperm h4, by fperm h5, by fperm h6,
     by fperm h7, by fperm h8, by fperm h9, by fperm h10, by fperm h11, by fperm h12, h14⟩⟩

private theorem vkab_edge_store_u64 {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : BitVec 64)
    {P : Mem 64 → Prop} {mR m : Mem 64} (hm : (VkabStepEdgeSlots base n ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 144#64
    let m1 := storeMem m i64 (p + 56#64) v0; let m2 := storeMem m1 i64 (p + 64#64) v1
    let m3 := storeMem m2 i64 (p + 72#64) v2; let m4 := storeMem m3 i64 (p + 80#64) v3
    let m5 := storeMem m4 i64 (p + 88#64) v4; let m6 := storeMem m5 i64 (p + 96#64) v5
    let m7 := storeMem m6 i64 (p + 104#64) v6; let m8 := storeMem m7 i64 (p + 112#64) v7
    let m9 := storeMem m8 i64 (p + 120#64) v8; let m10 := storeMem m9 i64 (p + 128#64) v9
    let m11 := storeMem m10 i64 (p + 136#64) v10
    (storeOk m i64 (p + 56#64) ∧ storeOk m1 i64 (p + 64#64) ∧ storeOk m2 i64 (p + 72#64) ∧
     storeOk m3 i64 (p + 80#64) ∧ storeOk m4 i64 (p + 88#64) ∧ storeOk m5 i64 (p + 96#64) ∧
     storeOk m6 i64 (p + 104#64) ∧ storeOk m7 i64 (p + 112#64) ∧ storeOk m8 i64 (p + 120#64) ∧
     storeOk m9 i64 (p + 128#64) ∧ storeOk m10 i64 (p + 136#64)) ∧
    (((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m1 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m2 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m3 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m4 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m5 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m6 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m7 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m8 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m9 ∧
     ((VkabStepEdgeSlots base n ⋆ P) ⋆ Eq mR) m10 ∧
     (VkabStepEdgeSlots base n ⋆ (P ⋆ Eq mR)) m11) := by
  have hOff := vkab_bv64_mul_off base i 144
  obtain ⟨q0, h1⟩ := vkab_edgeSlots_store64 hi (fld := 0) (by omega) v0 hm
  obtain ⟨q1, h2⟩ := vkab_edgeSlots_store64 hi (fld := 1) (by omega) v1 h1
  obtain ⟨q2, h3⟩ := vkab_edgeSlots_store64 hi (fld := 2) (by omega) v2 h2
  obtain ⟨q3, h4⟩ := vkab_edgeSlots_store64 hi (fld := 3) (by omega) v3 h3
  obtain ⟨q4, h5⟩ := vkab_edgeSlots_store64 hi (fld := 4) (by omega) v4 h4
  obtain ⟨q5, h6⟩ := vkab_edgeSlots_store64 hi (fld := 5) (by omega) v5 h5
  obtain ⟨q6, h7⟩ := vkab_edgeSlots_store64 hi (fld := 6) (by omega) v6 h6
  obtain ⟨q7, h8⟩ := vkab_edgeSlots_store64 hi (fld := 7) (by omega) v7 h7
  obtain ⟨q8, h9⟩ := vkab_edgeSlots_store64 hi (fld := 8) (by omega) v8 h8
  obtain ⟨q9, h10⟩ := vkab_edgeSlots_store64 hi (fld := 9) (by omega) v9 h9
  obtain ⟨q10, h11⟩ := vkab_edgeSlots_store64 hi (fld := 10) (by omega) v10 h10
  rw [← hOff] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
  rw [← hOff] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩,
    ⟨by fperm h1, by fperm h2, by fperm h3, by fperm h4, by fperm h5, by fperm h6,
     by fperm h7, by fperm h8, by fperm h9, by fperm h10, h11⟩⟩

private theorem vkab_u32x8_store_all {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabU32x8Slots base n ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 32#64
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 16#64) v4; let m6 := storeMem m5 i32 (p + 20#64) v5
    let m7 := storeMem m6 i32 (p + 24#64) v6; let m8 := storeMem m7 i32 (p + 28#64) v7
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
     storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
     storeOk m6 i32 (p + 24#64) ∧ storeOk m7 i32 (p + 28#64)) ∧
    (((VkabU32x8Slots base n ⋆ P) ⋆ Eq mR) m1 ∧ ((VkabU32x8Slots base n ⋆ P) ⋆ Eq mR) m2 ∧
     ((VkabU32x8Slots base n ⋆ P) ⋆ Eq mR) m3 ∧ ((VkabU32x8Slots base n ⋆ P) ⋆ Eq mR) m4 ∧
     ((VkabU32x8Slots base n ⋆ P) ⋆ Eq mR) m5 ∧ ((VkabU32x8Slots base n ⋆ P) ⋆ Eq mR) m6 ∧
     ((VkabU32x8Slots base n ⋆ P) ⋆ Eq mR) m7 ∧ (VkabU32x8Slots base n ⋆ (P ⋆ Eq mR)) m8) := by
  have hOff := vkab_bv64_mul_off base i 32
  obtain ⟨s0, h1⟩ := vkab_u32x8Slots_store hi (fld := 0) (by omega) v0 hm
  rw [show base + BitVec.ofNat 64 (32 * i.toNat) + BitVec.ofNat 64 (4 * 0) =
    base + i * 32#64 by simp [hOff]] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_u32x8Slots_store hi (fld := 1) (by omega) v1 h1
  obtain ⟨s2, h3⟩ := vkab_u32x8Slots_store hi (fld := 2) (by omega) v2 h2
  obtain ⟨s3, h4⟩ := vkab_u32x8Slots_store hi (fld := 3) (by omega) v3 h3
  obtain ⟨s4, h5⟩ := vkab_u32x8Slots_store hi (fld := 4) (by omega) v4 h4
  obtain ⟨s5, h6⟩ := vkab_u32x8Slots_store hi (fld := 5) (by omega) v5 h5
  obtain ⟨s6, h7⟩ := vkab_u32x8Slots_store hi (fld := 6) (by omega) v6 h6
  obtain ⟨s7, h8⟩ := vkab_u32x8Slots_store hi (fld := 7) (by omega) v7 h7
  rw [← hOff] at s1 s2 s3 s4 s5 s6 s7 h2 h3 h4 h5 h6 h7 h8
  exact ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7⟩,
    ⟨by fperm h1, by fperm h2, by fperm h3, by fperm h4, by fperm h5, by fperm h6,
     by fperm h7, h8⟩⟩

private theorem vkab_u32x4Slots_append (base : BitVec 64) (a b : Nat) :
    VkabU32x4Slots base (a + b) =
      (VkabU32x4Slots base a ⋆ VkabU32x4Slots (base + BitVec.ofNat 64 (16 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabU32x4Slots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabU32x4Slots]; rw [ih (base + 16#64)]
    have hptr : base + 16#64 + BitVec.ofNat 64 (16 * k) =
        base + BitVec.ofNat 64 (16 * (k + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_u32x4Slots_store {base : BitVec 64} {n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 4) (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabU32x4Slots base n ⋆ R) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (16 * idx) + BitVec.ofNat 64 (4 * fld)) ∧
    (VkabU32x4Slots base n ⋆ R)
      (storeMem m i32 (base + BitVec.ofNat 64 (16 * idx) + BitVec.ofNat 64 (4 * fld)) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_u32x4Slots_append, vkab_u32x4Slots_append] at hm
  simp only [VkabU32x4Slots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw4, hArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : ((fun mx => ∃ ws : List (BitVec 32), ws.length = 4 ∧
      array (t := i32) (base + BitVec.ofNat 64 (16 * idx)) ws mx) ⋆ _) m)
  obtain ⟨hst, hm'⟩ := vkab_array32_store (i := fld) (by omega) v
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hArr', hRest'⟩ := sep_iff.mp hm'
  have hEx : ((fun mx => ∃ ws : List (BitVec 32), ws.length = 4 ∧
      array (t := i32) (base + BitVec.ofNat 64 (16 * idx)) ws mx) ⋆ _) _ :=
    sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨ws.set fld v, by rw [List.length_set]; exact hw4, hArr'⟩,
      hRest'⟩
  rw [hn, vkab_u32x4Slots_append, vkab_u32x4Slots_append]
  simp only [VkabU32x4Slots]; fperm hEx

private theorem vkab_u32x4_store_all {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (v0 v1 v2 v3 : BitVec 32) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabU32x4Slots base n ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 16#64
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
     storeOk m3 i32 (p + 12#64)) ∧
    (((VkabU32x4Slots base n ⋆ P) ⋆ Eq mR) m1 ∧ ((VkabU32x4Slots base n ⋆ P) ⋆ Eq mR) m2 ∧
     ((VkabU32x4Slots base n ⋆ P) ⋆ Eq mR) m3 ∧ (VkabU32x4Slots base n ⋆ (P ⋆ Eq mR)) m4) := by
  have hOff := vkab_bv64_mul_off base i 16
  obtain ⟨s0, h1⟩ := vkab_u32x4Slots_store hi (fld := 0) (by omega) v0 hm
  rw [show base + BitVec.ofNat 64 (16 * i.toNat) + BitVec.ofNat 64 (4 * 0) =
    base + i * 16#64 by simp [hOff]] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_u32x4Slots_store hi (fld := 1) (by omega) v1 h1
  obtain ⟨s2, h3⟩ := vkab_u32x4Slots_store hi (fld := 2) (by omega) v2 h2
  obtain ⟨s3, h4⟩ := vkab_u32x4Slots_store hi (fld := 3) (by omega) v3 h3
  rw [← hOff] at s1 s2 s3 h2 h3 h4
  exact ⟨⟨s0, s1, s2, s3⟩, ⟨by fperm h1, by fperm h2, by fperm h3, h4⟩⟩

private theorem vkab_faceSlots_append (base : BitVec 64) (a b : Nat) :
    VkabStepFaceSlots base (a + b) =
      (VkabStepFaceSlots base a ⋆
       VkabStepFaceSlots (base + BitVec.ofNat 64 (128 * a)) b) := by
  induction a generalizing base with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, VkabStepFaceSlots]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    rw [Nat.succ_add]; simp only [VkabStepFaceSlots]; rw [ih (base + 128#64)]
    have hptr : base + 128#64 + BitVec.ofNat 64 (128 * k) =
        base + BitVec.ofNat 64 (128 * (k + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_faceSlots_store32 {base : BitVec 64} {n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 6) (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabStepFaceSlots base n ⋆ R) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (128 * idx) + BitVec.ofNat 64 (4 * fld)) ∧
    (VkabStepFaceSlots base n ⋆ R)
      (storeMem m i32 (base + BitVec.ofNat 64 (128 * idx) + BitVec.ofNat 64 (4 * fld)) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_faceSlots_append, vkab_faceSlots_append] at hm
  simp only [VkabStepFaceSlots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w32, w64, hw6, hw13, hSlot⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabStepFaceSlot (base + BitVec.ofNat 64 (128 * idx)) ⋆ _) m)
  obtain ⟨hst, hm'⟩ := vkab_array32_store (i := fld) (by omega) v
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSlot, hRest⟩) :
      (array (t := i32) (base + BitVec.ofNat 64 (128 * idx)) w32 ⋆ _) m)
  refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hPair, hRest'⟩ := sep_iff.mp
    (fperm% hm' : ((array (t := i32) (base + BitVec.ofNat 64 (128 * idx)) (w32.set fld v) ⋆
      array64 (base + BitVec.ofNat 64 (128 * idx) + 24#64) w64) ⋆ _) _)
  have hEx : (VkabStepFaceSlot (base + BitVec.ofNat 64 (128 * idx)) ⋆ _) _ :=
    sep_iff.mpr ⟨mA, mB, hu', hdj',
      ⟨w32.set fld v, w64, by rw [List.length_set]; exact hw6, hw13, hPair⟩, hRest'⟩
  rw [hn, vkab_faceSlots_append, vkab_faceSlots_append]
  simp only [VkabStepFaceSlots]; fperm hEx

private theorem vkab_faceSlots_store64 {base : BitVec 64} {n idx fld : Nat}
    (hidx : idx < n) (hfld : fld < 13) (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabStepFaceSlots base n ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (128 * idx) + BitVec.ofNat 64 (24 + 8 * fld)) ∧
    (VkabStepFaceSlots base n ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (128 * idx) + BitVec.ofNat 64 (24 + 8 * fld)) v) := by
  have hn : n = idx + (1 + (n - idx - 1)) := by omega
  rw [hn, vkab_faceSlots_append, vkab_faceSlots_append] at hm
  simp only [VkabStepFaceSlots] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨w32, w64, hw6, hw13, hSlot⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabStepFaceSlot (base + BitVec.ofNat 64 (128 * idx)) ⋆ _) m)
  obtain ⟨hst, hm'⟩ := vkab_array64_store (i := fld) (by omega) v
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSlot, hRest⟩) :
      (array64 (base + BitVec.ofNat 64 (128 * idx) + 24#64) w64 ⋆ _) m)
  have ha : base + BitVec.ofNat 64 (128 * idx) + 24#64 + BitVec.ofNat 64 (8 * fld) =
      base + BitVec.ofNat 64 (128 * idx) + BitVec.ofNat 64 (24 + 8 * fld) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [ha] at hst hm'; refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hPair, hRest'⟩ := sep_iff.mp
    (fperm% hm' : ((array (t := i32) (base + BitVec.ofNat 64 (128 * idx)) w32 ⋆
      array64 (base + BitVec.ofNat 64 (128 * idx) + 24#64) (w64.set fld v)) ⋆ _) _)
  have hEx : (VkabStepFaceSlot (base + BitVec.ofNat 64 (128 * idx)) ⋆ _) _ :=
    sep_iff.mpr ⟨mA, mB, hu', hdj',
      ⟨w32, w64.set fld v, hw6, by rw [List.length_set]; exact hw13, hPair⟩, hRest'⟩
  rw [hn, vkab_faceSlots_append, vkab_faceSlots_append]
  simp only [VkabStepFaceSlots]; fperm hEx

private theorem vkab_face_store_u32 {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (v0 v1 v2 v3 v4 v5 : BitVec 32) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepFaceSlots base n ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 128#64
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 16#64) v4; let m6 := storeMem m5 i32 (p + 20#64) v5
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
     storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64)) ∧
    (((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m1 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m3 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m4 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m5 ∧
     (VkabStepFaceSlots base n ⋆ (P ⋆ Eq mR)) m6) := by
  have hOff := vkab_bv64_mul_off base i 128
  obtain ⟨s0, h1⟩ := vkab_faceSlots_store32 hi (fld := 0) (by omega) v0 hm
  rw [show base + BitVec.ofNat 64 (128 * i.toNat) + BitVec.ofNat 64 (4 * 0) =
    base + i * 128#64 by simp [hOff]] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_faceSlots_store32 hi (fld := 1) (by omega) v1 h1
  obtain ⟨s2, h3⟩ := vkab_faceSlots_store32 hi (fld := 2) (by omega) v2 h2
  obtain ⟨s3, h4⟩ := vkab_faceSlots_store32 hi (fld := 3) (by omega) v3 h3
  obtain ⟨s4, h5⟩ := vkab_faceSlots_store32 hi (fld := 4) (by omega) v4 h4
  obtain ⟨s5, h6⟩ := vkab_faceSlots_store32 hi (fld := 5) (by omega) v5 h5
  rw [← hOff] at s1 s2 s3 s4 s5 h2 h3 h4 h5 h6
  exact ⟨⟨s0, s1, s2, s3, s4, s5⟩, ⟨by fperm h1, by fperm h3, by fperm h4, by fperm h5, h6⟩⟩

private theorem vkab_face_store_u64 {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 64)
    {P : Mem 64 → Prop} {mR m : Mem 64} (hm : (VkabStepFaceSlots base n ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 128#64
    let m1 := storeMem m i64 (p + 24#64) q0; let m2 := storeMem m1 i64 (p + 32#64) q1
    let m3 := storeMem m2 i64 (p + 40#64) q2; let m4 := storeMem m3 i64 (p + 48#64) q3
    let m5 := storeMem m4 i64 (p + 56#64) q4; let m6 := storeMem m5 i64 (p + 64#64) q5
    let m7 := storeMem m6 i64 (p + 72#64) q6; let m8 := storeMem m7 i64 (p + 80#64) q7
    let m9 := storeMem m8 i64 (p + 88#64) q8; let m10 := storeMem m9 i64 (p + 96#64) q9
    let m11 := storeMem m10 i64 (p + 104#64) q10; let m12 := storeMem m11 i64 (p + 112#64) q11
    let m13 := storeMem m12 i64 (p + 120#64) q12
    (storeOk m i64 (p + 24#64) ∧ storeOk m1 i64 (p + 32#64) ∧ storeOk m2 i64 (p + 40#64) ∧
     storeOk m3 i64 (p + 48#64) ∧ storeOk m4 i64 (p + 56#64) ∧ storeOk m5 i64 (p + 64#64) ∧
     storeOk m6 i64 (p + 72#64) ∧ storeOk m7 i64 (p + 80#64) ∧ storeOk m8 i64 (p + 88#64) ∧
     storeOk m9 i64 (p + 96#64) ∧ storeOk m10 i64 (p + 104#64) ∧
     storeOk m11 i64 (p + 112#64) ∧ storeOk m12 i64 (p + 120#64)) ∧
    (((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m1 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m2 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m3 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m4 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m5 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m6 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m7 ∧
     ((VkabStepFaceSlots base n ⋆ P) ⋆ Eq mR) m8 ∧
     (VkabStepFaceSlots base n ⋆ (P ⋆ Eq mR)) m13) := by
  have hOff := vkab_bv64_mul_off base i 128
  obtain ⟨s0, h1⟩ := vkab_faceSlots_store64 hi (fld := 0) (by omega) q0 hm
  obtain ⟨s1, h2⟩ := vkab_faceSlots_store64 hi (fld := 1) (by omega) q1 h1
  obtain ⟨s2, h3⟩ := vkab_faceSlots_store64 hi (fld := 2) (by omega) q2 h2
  obtain ⟨s3, h4⟩ := vkab_faceSlots_store64 hi (fld := 3) (by omega) q3 h3
  obtain ⟨s4, h5⟩ := vkab_faceSlots_store64 hi (fld := 4) (by omega) q4 h4
  obtain ⟨s5, h6⟩ := vkab_faceSlots_store64 hi (fld := 5) (by omega) q5 h5
  obtain ⟨s6, h7⟩ := vkab_faceSlots_store64 hi (fld := 6) (by omega) q6 h6
  obtain ⟨s7, h8⟩ := vkab_faceSlots_store64 hi (fld := 7) (by omega) q7 h7
  obtain ⟨s8, h9⟩ := vkab_faceSlots_store64 hi (fld := 8) (by omega) q8 h8
  obtain ⟨s9, h10⟩ := vkab_faceSlots_store64 hi (fld := 9) (by omega) q9 h9
  obtain ⟨s10, h11⟩ := vkab_faceSlots_store64 hi (fld := 10) (by omega) q10 h10
  obtain ⟨s11, h12⟩ := vkab_faceSlots_store64 hi (fld := 11) (by omega) q11 h11
  obtain ⟨s12, h13⟩ := vkab_faceSlots_store64 hi (fld := 12) (by omega) q12 h12
  rw [← hOff] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  rw [← hOff] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩,
    ⟨by fperm h1, by fperm h2, by fperm h3, by fperm h4, by fperm h5, by fperm h6,
     by fperm h7, by fperm h8, h13⟩⟩

private theorem vkab_shellSlots_eq_pcurve (base : BitVec 64) (n : Nat) :
    VkabStepShellSlots base n = VkabStepPcurveSlots base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih => simp only [VkabStepShellSlots, VkabStepPcurveSlots, VkabStepShellSlot, ih]

private theorem vkab_descSlot_store {p : BitVec 64} {fld : Nat} (hfld : fld < 24)
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabStepV3DescSlot p ⋆ R) m) :
    storeOk m i64 (p + BitVec.ofNat 64 (8 * fld)) ∧
    (VkabStepV3DescSlot p ⋆ R) (storeMem m i64 (p + BitVec.ofNat 64 (8 * fld)) v) := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw24, hArr⟩, hRest⟩ := sep_iff.mp hm
  obtain ⟨hst, hm'⟩ := vkab_array64_store (i := fld) (by omega) v
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  refine ⟨hst, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hArr', hRest'⟩ := sep_iff.mp hm'
  exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨ws.set fld v, by rw [List.length_set]; exact hw24, hArr'⟩,
    hRest'⟩

private theorem vkab_desc_store_lo12 {p : BitVec 64}
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepV3DescSlot p ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 p w0; let m2 := storeMem m1 i64 (p + 8#64) w1
    let m3 := storeMem m2 i64 (p + 16#64) w2; let m4 := storeMem m3 i64 (p + 24#64) w3
    let m5 := storeMem m4 i64 (p + 32#64) w4; let m6 := storeMem m5 i64 (p + 40#64) w5
    let m7 := storeMem m6 i64 (p + 48#64) w6; let m8 := storeMem m7 i64 (p + 56#64) w7
    let m9 := storeMem m8 i64 (p + 64#64) w8; let m10 := storeMem m9 i64 (p + 72#64) w9
    let m11 := storeMem m10 i64 (p + 80#64) w10; let m12 := storeMem m11 i64 (p + 88#64) w11
    (storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
     storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
     storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
     storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64)) ∧
    (((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m1 ∧ ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m2 ∧
     ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m3 ∧ ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m4 ∧
     ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m5 ∧ ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m6 ∧
     ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m7 ∧ ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m8 ∧
     ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m9 ∧ ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m10 ∧
     ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m11 ∧ (VkabStepV3DescSlot p ⋆ (P ⋆ Eq mR)) m12) := by
  obtain ⟨s0, h1⟩ := vkab_descSlot_store (fld := 0) (by omega) w0 hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_descSlot_store (fld := 1) (by omega) w1 h1
  obtain ⟨s2, h3⟩ := vkab_descSlot_store (fld := 2) (by omega) w2 h2
  obtain ⟨s3, h4⟩ := vkab_descSlot_store (fld := 3) (by omega) w3 h3
  obtain ⟨s4, h5⟩ := vkab_descSlot_store (fld := 4) (by omega) w4 h4
  obtain ⟨s5, h6⟩ := vkab_descSlot_store (fld := 5) (by omega) w5 h5
  obtain ⟨s6, h7⟩ := vkab_descSlot_store (fld := 6) (by omega) w6 h6
  obtain ⟨s7, h8⟩ := vkab_descSlot_store (fld := 7) (by omega) w7 h7
  obtain ⟨s8, h9⟩ := vkab_descSlot_store (fld := 8) (by omega) w8 h8
  obtain ⟨s9, h10⟩ := vkab_descSlot_store (fld := 9) (by omega) w9 h9
  obtain ⟨s10, h11⟩ := vkab_descSlot_store (fld := 10) (by omega) w10 h10
  obtain ⟨s11, h12⟩ := vkab_descSlot_store (fld := 11) (by omega) w11 h11
  exact ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩,
    ⟨by fperm h1, by fperm h2, by fperm h3, by fperm h4, by fperm h5, by fperm h6,
     by fperm h7, by fperm h8, by fperm h9, by fperm h10, by fperm h11, h12⟩⟩

private theorem vkab_desc_store_hi12 {p : BitVec 64}
    (w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 : BitVec 64)
    {P : Mem 64 → Prop} {mR m : Mem 64} (hm : (VkabStepV3DescSlot p ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 (p + 96#64) w12; let m2 := storeMem m1 i64 (p + 104#64) w13
    let m3 := storeMem m2 i64 (p + 112#64) w14; let m4 := storeMem m3 i64 (p + 120#64) w15
    let m5 := storeMem m4 i64 (p + 128#64) w16; let m6 := storeMem m5 i64 (p + 136#64) w17
    let m7 := storeMem m6 i64 (p + 144#64) w18; let m8 := storeMem m7 i64 (p + 152#64) w19
    let m9 := storeMem m8 i64 (p + 160#64) w20; let m10 := storeMem m9 i64 (p + 168#64) w21
    let m11 := storeMem m10 i64 (p + 176#64) w22; let m12 := storeMem m11 i64 (p + 184#64) w23
    (storeOk m i64 (p + 96#64) ∧ storeOk m1 i64 (p + 104#64) ∧ storeOk m2 i64 (p + 112#64) ∧
     storeOk m3 i64 (p + 120#64) ∧ storeOk m4 i64 (p + 128#64) ∧ storeOk m5 i64 (p + 136#64) ∧
     storeOk m6 i64 (p + 144#64) ∧ storeOk m7 i64 (p + 152#64) ∧ storeOk m8 i64 (p + 160#64) ∧
     storeOk m9 i64 (p + 168#64) ∧ storeOk m10 i64 (p + 176#64) ∧ storeOk m11 i64 (p + 184#64)) ∧
    (((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m2 ∧ ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m4 ∧
     ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m6 ∧ ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m8 ∧
     ((VkabStepV3DescSlot p ⋆ P) ⋆ Eq mR) m12) := by
  obtain ⟨s0, h1⟩ := vkab_descSlot_store (fld := 12) (by omega) w12 hm
  obtain ⟨s1, h2⟩ := vkab_descSlot_store (fld := 13) (by omega) w13 h1
  obtain ⟨s2, h3⟩ := vkab_descSlot_store (fld := 14) (by omega) w14 h2
  obtain ⟨s3, h4⟩ := vkab_descSlot_store (fld := 15) (by omega) w15 h3
  obtain ⟨s4, h5⟩ := vkab_descSlot_store (fld := 16) (by omega) w16 h4
  obtain ⟨s5, h6⟩ := vkab_descSlot_store (fld := 17) (by omega) w17 h5
  obtain ⟨s6, h7⟩ := vkab_descSlot_store (fld := 18) (by omega) w18 h6
  obtain ⟨s7, h8⟩ := vkab_descSlot_store (fld := 19) (by omega) w19 h7
  obtain ⟨s8, h9⟩ := vkab_descSlot_store (fld := 20) (by omega) w20 h8
  obtain ⟨s9, h10⟩ := vkab_descSlot_store (fld := 21) (by omega) w21 h9
  obtain ⟨s10, h11⟩ := vkab_descSlot_store (fld := 22) (by omega) w22 h10
  obtain ⟨s11, h12⟩ := vkab_descSlot_store (fld := 23) (by omega) w23 h11
  exact ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩,
    ⟨by fperm h2, by fperm h4, by fperm h6, by fperm h8, by fperm h12⟩⟩

private theorem vkab_loopsOk_max_bounds {sh : VkabShellModel} (h : VkabShellLoopsOk sh) :
    sh.hdr.nVerts ≤ 16384 ∧ sh.hdr.nCtrlPts ≤ 16384 ∧ sh.hdr.nKnots ≤ 16384 ∧
    sh.hdr.nPcurvePts ≤ 16384 ∧ sh.hdr.nPcurves ≤ 16384 ∧ sh.hdr.nEdges ≤ 16384 ∧
    sh.hdr.nHes ≤ 16384 ∧ sh.hdr.nLoops ≤ 16384 ∧ sh.hdr.nFaces ≤ 16384 ∧
    sh.hdr.nShells ≤ 16384 ∧ sh.hdr.nSolids ≤ 16384 ∧
    (∀ (fi : Nat) (hfi : fi < sh.faces.length), (sh.faces[fi]'hfi).surfId < sh.hdr.nSurfs) := by
  rcases h with ⟨_, a1, _, _, _, _, a2, _, a3, _, a4, _, a5, _, _, a6, _, _, a7, _, _,
    _, a8, _, _, a9, _, _, a10, _, _, a11, _, _, _, _, _, _, _, _, _, hFcs, _⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, fun fi hfi => (hFcs fi hfi).2.1⟩

private theorem vkab_surf_pack_ro {p : BitVec 64} {s : VkabSurfModel} {m : Mem 64}
    (h : VkabSurfRoAt p s m) :
    loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.cx) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.cy) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.cz) ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.ux) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.uy) ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.uz) ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.wx) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 s.wy) ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.wz) ∧
    loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 s.r1) ∧
    loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 s.r2) := by
  rcases h with ⟨_, _, lK, _, lCx, lCy, lCz, lUx, lUy, lUz, _, _, _, lWx, lWy, lWz, lR1, lR2⟩
  exact ⟨lK, lCx, lCy, lCz, lUx, lUy, lUz, lWx, lWy, lWz, lR1, lR2⟩

private theorem vkab_bufs_desc_ro {p : BitVec 64} {sh : VkabShellModel} {caps : VkabShellCaps}
    {m : Mem 64} (h : VkabShellBufsRoAt p sh caps m) (hFit : VkabShellCapsFit sh.hdr caps) :
    ∃ ssp shp slp sfp sshp ssop : BitVec 64,
      loadVal m i64 (p + 16#64) = some ssp ∧ loadVal m i64 (p + 112#64) = some shp ∧
      loadVal m i64 (p + 128#64) = some slp ∧ loadVal m i64 (p + 144#64) = some sfp ∧
      loadVal m i64 (p + 160#64) = some sshp ∧ loadVal m i64 (p + 176#64) = some ssop ∧
      sh.surfs.length = sh.hdr.nSurfs ∧ sh.hes.length = sh.hdr.nHes ∧
      sh.loops.length = sh.hdr.nLoops ∧ sh.faces.length = sh.hdr.nFaces ∧
      sh.shells.length = sh.hdr.nShells ∧ sh.solids.length = sh.hdr.nSolids ∧
      (∀ (i : Nat) (hi : i < sh.surfs.length),
        VkabSurfRoAt (ssp + BitVec.ofNat 64 (128 * i)) (sh.surfs[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.hes.length),
        VkabStepHeRoAt (shp + BitVec.ofNat 64 (32 * i)) (sh.hes[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.loops.length),
        VkabStepLoopRoAt (slp + BitVec.ofNat 64 (16 * i)) (sh.loops[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.faces.length),
        VkabFaceRoAt (sfp + BitVec.ofNat 64 (64 * i)) (sh.faces[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.shells.length),
        VkabStepShellRoAt (sshp + BitVec.ofNat 64 (32 * i)) (sh.shells[i]'hi) m) ∧
      (∀ (i : Nat) (hi : i < sh.solids.length),
        VkabStepSolidRoAt (ssop + BitVec.ofNat 64 (16 * i)) (sh.solids[i]'hi) m) := by
  rcases h with ⟨_, ssp, _, _, _, _, _, shp, slp, sfp, sshp, ssop,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, lssp, _, _, _, _, _, _, _, _, _, _, _, lshp, _, lslp, _, lsfp, _, lsshp, _, lssop, _,
    hLens, _, ⟨_, hSurfs⟩, _, _, _, _, _, hHes, hLps, hFcs, hShs, hSols⟩
  obtain ⟨_, hls, _, _, _, _, _, hlh, hll, hlf, hlsh, hlsol⟩ := hLens hFit
  exact ⟨ssp, shp, slp, sfp, sshp, ssop, lssp, lshp, lslp, lsfp, lsshp, lssop,
    hls, hlh, hll, hlf, hlsh, hlsol, fun i hi => (hSurfs i hi).2, hHes, hLps, hFcs, hShs, hSols⟩

private theorem vkab_hdr_desc_ro {p : BitVec 64} {h : VkabShellHdrModel} {m : Mem 64}
    (hH : VkabShellHdrRoAt p h m) :
    loadVal m i64 p = some (BitVec.ofNat 64 h.nVerts) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 h.nCtrlPts) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.nKnots) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.nPcurvePts) ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.nPcurves) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.nEdges) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 h.coordScale) := by
  rcases hH with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    lnv, _, lnc, lnk, lnp2, lnpc, lne, _, _, _, _, _, lcs, _⟩
  exact ⟨lnv, lnc, lnk, lnp2, lnpc, lne, lcs⟩

private theorem vkab_frame_hdr_bufs {P R : Mem 64 → Prop} {hdrPtr bufsPtr : BitVec 64}
    {sh : VkabShellModel} {srcCaps : VkabShellCaps} {m : Mem 64} (hm : (P ⋆ R) m)
    (hR : ∀ mR, R mR → VkabShellHdrRoAt hdrPtr sh.hdr mR ∧
      VkabShellBufsRoAt bufsPtr sh srcCaps mR) :
    VkabShellHdrRoAt hdrPtr sh.hdr m ∧ VkabShellBufsRoAt bufsPtr sh srcCaps m := by
  obtain ⟨m1, m2, hu, hdj, hP, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  obtain ⟨hH, hB⟩ := hR m2 hRm
  constructor
  · rcases hH with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
      l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
      loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
      loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
      loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
      loadVal_frame hEq l12, loadVal_frame hEq l13⟩
  · rcases hB with ⟨vp, sp, cp, kp, p2p, pcp, ep, hp, lp, fp, shp, sop,
      n1, n2, n3, n4, n5, n6, n7, n8, o1, o2, o3, o4,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
      l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19,
      l20, l21, l22, l23, hLn, f1, ⟨hs56, f2⟩, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩
    refine ⟨vp, sp, cp, kp, p2p, pcp, ep, hp, lp, fp, shp, sop,
      n1, n2, n3, n4, n5, n6, n7, n8, o1, o2, o3, o4,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
      loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
      loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
      loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
      loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14, loadVal_frame hEq l15,
      loadVal_frame hEq l16, loadVal_frame hEq l17, loadVal_frame hEq l18, loadVal_frame hEq l19,
      loadVal_frame hEq l20, loadVal_frame hEq l21, loadVal_frame hEq l22, loadVal_frame hEq l23,
      hLn, ?_, ⟨hs56, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; rcases f1 i hi with ⟨b1, b2, b3, b4, x0, x1, x2, x3⟩
      exact ⟨b1, b2, b3, b4, loadVal_frame hEq x0, loadVal_frame hEq x1,
        loadVal_frame hEq x2, loadVal_frame hEq x3⟩
    · intro i hi
      rcases f2 i hi with ⟨hne, hr, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13,
        x14, x15, x16⟩
      exact ⟨hne, hr, loadVal_frame hEq x0, loadVal_frame hEq x1, loadVal_frame hEq x2,
        loadVal_frame hEq x3, loadVal_frame hEq x4, loadVal_frame hEq x5, loadVal_frame hEq x6,
        loadVal_frame hEq x7, loadVal_frame hEq x8, loadVal_frame hEq x9, loadVal_frame hEq x10,
        loadVal_frame hEq x11, loadVal_frame hEq x12, loadVal_frame hEq x13, loadVal_frame hEq x14,
        loadVal_frame hEq x15, loadVal_frame hEq x16⟩
    · intro i hi; rcases f3 i hi with ⟨b1, b2, b3, b4, x0, x1, x2, x3⟩
      exact ⟨b1, b2, b3, b4, loadVal_frame hEq x0, loadVal_frame hEq x1,
        loadVal_frame hEq x2, loadVal_frame hEq x3⟩
    · intro i hi; rcases f4 i hi with ⟨b1, b2, x0, x1⟩
      exact ⟨b1, b2, loadVal_frame hEq x0, loadVal_frame hEq x1⟩
    · intro i hi; rcases f5 i hi with ⟨b1, b2, x0, x1⟩
      exact ⟨b1, b2, loadVal_frame hEq x0, loadVal_frame hEq x1⟩
    · intro i hi; rcases f6 i hi with ⟨b1, b2, b3, b4, b5, b6, x0, x1, x2, x3, x4, x5⟩
      exact ⟨b1, b2, b3, b4, b5, b6, loadVal_frame hEq x0, loadVal_frame hEq x1,
        loadVal_frame hEq x2, loadVal_frame hEq x3, loadVal_frame hEq x4, loadVal_frame hEq x5⟩
    · intro i hi
      rcases f7 i hi with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
        b17, b18, b19, b20, b21, b22, b23, b24,
        x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
        x20, x21, x22, x23⟩
      exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
        b17, b18, b19, b20, b21, b22, b23, b24,
        loadVal_frame hEq x0, loadVal_frame hEq x1, loadVal_frame hEq x2, loadVal_frame hEq x3,
        loadVal_frame hEq x4, loadVal_frame hEq x5, loadVal_frame hEq x6, loadVal_frame hEq x7,
        loadVal_frame hEq x8, loadVal_frame hEq x9, loadVal_frame hEq x10, loadVal_frame hEq x11,
        loadVal_frame hEq x12, loadVal_frame hEq x13, loadVal_frame hEq x14, loadVal_frame hEq x15,
        loadVal_frame hEq x16, loadVal_frame hEq x17, loadVal_frame hEq x18, loadVal_frame hEq x19,
        loadVal_frame hEq x20, loadVal_frame hEq x21, loadVal_frame hEq x22, loadVal_frame hEq x23⟩
    · intro i hi; rcases f8 i hi with ⟨b1, b2, b3, b4, b5, b6, b7, x0, x1, x2, x3, x4, x5, x6⟩
      exact ⟨b1, b2, b3, b4, b5, b6, b7, loadVal_frame hEq x0, loadVal_frame hEq x1,
        loadVal_frame hEq x2, loadVal_frame hEq x3, loadVal_frame hEq x4, loadVal_frame hEq x5,
        loadVal_frame hEq x6⟩
    · intro i hi; rcases f9 i hi with ⟨b1, b2, b3, b4, x0, x1, x2, x3⟩
      exact ⟨b1, b2, b3, b4, loadVal_frame hEq x0, loadVal_frame hEq x1,
        loadVal_frame hEq x2, loadVal_frame hEq x3⟩
    · intro i hi
      rcases f10 i hi with ⟨b1, b2, b3, b4, b5, b6, b7, b8, x0, x1, x2, x3, x4, x5, x6, x7⟩
      exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, loadVal_frame hEq x0, loadVal_frame hEq x1,
        loadVal_frame hEq x2, loadVal_frame hEq x3, loadVal_frame hEq x4, loadVal_frame hEq x5,
        loadVal_frame hEq x6, loadVal_frame hEq x7⟩
    · intro i hi; rcases f11 i hi with ⟨b1, b2, b3, b4, b5, x0, x1, x2, x3, x4⟩
      exact ⟨b1, b2, b3, b4, b5, loadVal_frame hEq x0, loadVal_frame hEq x1,
        loadVal_frame hEq x2, loadVal_frame hEq x3, loadVal_frame hEq x4⟩
    · intro i hi; rcases f12 i hi with ⟨b1, b2, b3, x0, x1, x2⟩
      exact ⟨b1, b2, b3, loadVal_frame hEq x0, loadVal_frame hEq x1, loadVal_frame hEq x2⟩

/-! ## 2. Function `23`: `brep_vkab_pack_step_v3_geom_wp` -/

/-- 23. `brep_vkab_pack_step_v3_geom_wp` (pack vertices, B-spline pools, pcurves & edges). -/
public theorem vkab_pack_step_v3_geom_wp (Γ : Env) :
    ∀ xs m Q X, vkabPackStepV3GeomSpec xs m Q X →
      Func.wp Γ brep_vkab_pack_step_v3_geom.body xs m Q X := by
  dsimp [brep_vkab_pack_step_v3_geom]
  rintro ⟨hdrPtr, bufsPtr, sbPtr, ⟨⟩⟩ m Q X
    ⟨sh, srcCaps, vCap, cCap, kCap, p2Cap, pcCap, eCap, R, hHdr0, _, hRRo, hLoopsOk, hSrcFit,
     ⟨dvp, dcp, dkp, dp2p, dpcp, dep, hvc64, hcc64, hkc64, hp2c64, hpcc64, hec64,
      ldvp0, lvc0, ldcp0, lcc0, ldkp0, lkc0, ldp2p0, lp2c0, ldpcp0, lpcc0, ldep0, lec0,
      ⟨hdvpNe, hdepNe, hdcpNe, hdkpNe, hdp2pNe, hdpcpNe⟩, hOnFit⟩, hQ⟩
  unfold Func.wp brep_vkab_pack_step_v3_geom_body
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      ((sh.hdr.nVerts ≤ vCap ∧ sh.hdr.nCtrlPts ≤ cCap ∧ sh.hdr.nKnots ≤ kCap ∧
        sh.hdr.nPcurvePts ≤ p2Cap ∧ sh.hdr.nPcurves ≤ pcCap ∧ sh.hdr.nEdges ≤ eCap) →
        rc = 1#64 ∧ ∃ Q' : Mem 64 → Prop, (Q' ⋆ R) m') →
      (¬ (sh.hdr.nVerts ≤ vCap ∧ sh.hdr.nCtrlPts ≤ cCap ∧ sh.hdr.nKnots ≤ kCap ∧
          sh.hdr.nPcurvePts ≤ p2Cap ∧ sh.hdr.nPcurves ≤ pcCap ∧ sh.hdr.nEdges ≤ eCap) →
        rc = 5#64 ∧ m' = m) → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF5 : VkabHold (¬ (sh.hdr.nVerts ≤ vCap ∧ sh.hdr.nCtrlPts ≤ cCap ∧ sh.hdr.nKnots ≤ kCap ∧
      sh.hdr.nPcurvePts ≤ p2Cap ∧ sh.hdr.nPcurves ≤ pcCap ∧ sh.hdr.nEdges ≤ eCap) →
      Q (5#64, ()) m) :=
    ⟨fun hNo => hHold.val 5#64 m (fun hf => absurd hf hNo) (fun _ => ⟨rfl, rfl⟩)⟩
  rcases hHdr0 with ⟨hnv, _, hnc, hnk, hnp2, hnpc, hne, _, _, _, _, _, _, _,
    lnv, _, lnc, lnk, lnp2, lnpc, lne, _, _, _, _, _, _, _⟩
  fsteps_straight; apply vkab_wp_load64 lnv; fsteps_straight; apply vkab_wp_load64 lnc
  fsteps_straight; apply vkab_wp_load64 lnk; fsteps_straight; apply vkab_wp_load64 lnp2
  fsteps_straight; apply vkab_wp_load64 lnpc; fsteps_straight; apply vkab_wp_load64 lne
  fsteps_straight; apply vkab_wp_load64 lvc0; fsteps_straight; fguard => h0 hC1
  · exact hF5.val fun h => by
      rw [vkab_bv64_ofNat_toNat hvc64, vkab_bv64_ofNat_toNat hnv] at h0; omega
  fsteps_straight; apply vkab_wp_load64 lcc0; fsteps_straight; fguard => h0 hC2
  · exact hF5.val fun h => by
      rw [vkab_bv64_ofNat_toNat hcc64, vkab_bv64_ofNat_toNat hnc] at h0; omega
  fsteps_straight; apply vkab_wp_load64 lkc0; fsteps_straight; fguard => h0 hC3
  · exact hF5.val fun h => by
      rw [vkab_bv64_ofNat_toNat hkc64, vkab_bv64_ofNat_toNat hnk] at h0; omega
  fsteps_straight; apply vkab_wp_load64 lp2c0; fsteps_straight; fguard => h0 hC4
  · exact hF5.val fun h => by
      rw [vkab_bv64_ofNat_toNat hp2c64, vkab_bv64_ofNat_toNat hnp2] at h0; omega
  fsteps_straight; apply vkab_wp_load64 lpcc0; fsteps_straight; fguard => h0 hC5
  · exact hF5.val fun h => by
      rw [vkab_bv64_ofNat_toNat hpcc64, vkab_bv64_ofNat_toNat hnpc] at h0; omega
  fsteps_straight; apply vkab_wp_load64 lec0; fsteps_straight; fguard => h0 hC6
  · exact hF5.val fun h => by
      rw [vkab_bv64_ofNat_toNat hec64, vkab_bv64_ofNat_toNat hne] at h0; omega
  have hFits : sh.hdr.nVerts ≤ vCap ∧ sh.hdr.nCtrlPts ≤ cCap ∧ sh.hdr.nKnots ≤ kCap ∧
      sh.hdr.nPcurvePts ≤ p2Cap ∧ sh.hdr.nPcurves ≤ pcCap ∧ sh.hdr.nEdges ≤ eCap :=
    ⟨vkab_nat_le_of_bv_le hnv hvc64 hC1, vkab_nat_le_of_bv_le hnc hcc64 hC2,
     vkab_nat_le_of_bv_le hnk hkc64 hC3, vkab_nat_le_of_bv_le hnp2 hp2c64 hC4,
     vkab_nat_le_of_bv_le hnpc hpcc64 hC5, vkab_nat_le_of_bv_le hne hec64 hC6⟩
  obtain ⟨hRSb, hMemAll⟩ := hOnFit hFits
  let QSlots := VkabWord64Slots dvp (4 * sh.hdr.nVerts) ⋆
    VkabWord64Slots dcp (4 * sh.hdr.nCtrlPts) ⋆ VkabWord64Slots dkp (2 * sh.hdr.nKnots) ⋆
    VkabWord64Slots dp2p (2 * sh.hdr.nPcurvePts) ⋆ VkabStepPcurveSlots dpcp sh.hdr.nPcurves ⋆
    VkabStepEdgeSlots dep sh.hdr.nEdges
  obtain ⟨mS, mR, huR, hdjR, hSlots0, hRm⟩ := sep_iff.mp (fperm% hMemAll : (QSlots ⋆ R) m)
  have hMem0 : (QSlots ⋆ Eq mR) m := sep_iff.mpr ⟨mS, mR, huR, hdjR, hSlots0, rfl⟩
  obtain ⟨ldvp, ldcp, ldkp, ldp2p, ldpcp, ldep⟩ := hRSb mR hRm
  obtain ⟨_, hBufsR⟩ := hRRo mR hRm
  rcases hBufsR with ⟨svp, _, scp, skp, sp2p, spcp, sep, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hscpNe, hskpNe, hsp2pNe, hspcpNe,
    _, _, _, _, _, _, _, _, _, _, _, _,
    lsvp, _, _, _, lscp, _, lskp, _, lsp2p, _, lspcp, _, lsep, _, _, _, _, _, _, _, _, _, _, _,
    hLens, hVerts, _, hCtrls, hKnots, hPt2s, hPcs, hEds, _, _, _, _, _⟩
  obtain ⟨hlv, _, hlc, hlk, hlp2, hlpc, hle, _, _, _, _, _⟩ := hLens hSrcFit
  obtain ⟨hNVm, hNCm, hNKm, hNP2m, hNPCm, hNEm, _, _, _, _, _, _⟩ :=
    vkab_loopsOk_max_bounds hLoopsOk
  fsteps_straight; apply vkab_wp_ld64_eq hMem0 ldvp; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq hMem0 ldep; fsteps_straight; fguard => _ _
  apply wp_join_group (ts := []) (P := fun () mx => m = mx)
  · rintro _J1 ⟨⟩ _ rfl
    apply wp_join_group (ts := []) (P := fun () mx => m = mx)
    · rintro _J2 ⟨⟩ _ rfl
      apply wp_join_group (ts := []) (P := fun () mx => m = mx)
      · rintro _J3 ⟨⟩ _ rfl
        apply wp_join_group (ts := []) (P := fun () mx => m = mx)
        · rintro _J4 ⟨⟩ _ rfl
          fsteps_straight
          floop_inv (inv := fun (i, ()) ml => i.toNat ≤ sh.hdr.nVerts ∧ (QSlots ⋆ Eq mR) ml)
            (μ := fun (i, ()) => sh.hdr.nVerts - i.toNat)
          · fjump; exact ⟨Nat.zero_le _, hMem0⟩
          · rename_i ml ih hiLe hMemI
            fsteps_straight; fguard => hiLt _
            · rw [vkab_bv64_ofNat_toNat hnv] at hiLt
              have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
              rcases hVerts i.toNat (by omega) with ⟨_, _, _, _, _, lx, ly, lz⟩
              rw [← vkab_bv64_mul_off svp i 32] at lx ly lz
              obtain ⟨s0, s1, s2, s3, h1, h2, h3, h4⟩ := vkab_w64_store4_at hiLt i
                (BitVec.ofInt 64 (sh.verts[i.toNat]'(by omega)).pt.xS)
                (BitVec.ofInt 64 (sh.verts[i.toNat]'(by omega)).pt.yS)
                (BitVec.ofInt 64 (sh.verts[i.toNat]'(by omega)).pt.zS) (fperm% hMemI)
              fsteps_straight; apply vkab_wp_ld64_eq hMemI ldvp
              fsteps_straight; apply vkab_wp_store64 s0
              fsteps_straight; apply vkab_wp_ld64_eq h1 ldvp
              fsteps_straight; apply vkab_wp_ld64_eq h1 lsvp
              fsteps_straight; apply vkab_wp_ld64_eq h1 lx
              fsteps_straight; apply vkab_wp_store64 s1
              fsteps_straight; apply vkab_wp_ld64_eq h2 ldvp
              fsteps_straight; apply vkab_wp_ld64_eq h2 lsvp
              fsteps_straight; apply vkab_wp_ld64_eq h2 ly
              fsteps_straight; apply vkab_wp_store64 s2
              fsteps_straight; apply vkab_wp_ld64_eq h3 ldvp
              fsteps_straight; apply vkab_wp_ld64_eq h3 lsvp
              fsteps_straight; apply vkab_wp_ld64_eq h3 lz
              fsteps_straight; apply vkab_wp_store64 s3; fsteps_straight; fjump
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
              · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega, by fperm h4⟩
            · fsteps_straight
              floop_inv (inv := fun (i, ()) ml2 => i.toNat ≤ sh.hdr.nCtrlPts ∧ (QSlots ⋆ Eq mR) ml2)
                (μ := fun (i, ()) => sh.hdr.nCtrlPts - i.toNat)
              · fjump; exact ⟨Nat.zero_le _, hMemI⟩
              · rename_i ml2 ih hiLe hMemI2
                fsteps_straight; fguard => hiLt _
                · rw [vkab_bv64_ofNat_toNat hnc] at hiLt
                  have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                  rcases hCtrls i.toNat (by omega) with ⟨_, _, _, _, lx, ly, lz, lw⟩
                  rw [← vkab_bv64_mul_off scp i 32] at lx ly lz lw
                  obtain ⟨s0, s1, s2, s3, h1, h2, h3, h4⟩ := vkab_w64_store4_at hiLt
                    (BitVec.ofInt 64 (sh.ctrlPts[i.toNat]'(by omega)).pt.xS)
                    (BitVec.ofInt 64 (sh.ctrlPts[i.toNat]'(by omega)).pt.yS)
                    (BitVec.ofInt 64 (sh.ctrlPts[i.toNat]'(by omega)).pt.zS)
                    (BitVec.ofNat 64 (sh.ctrlPts[i.toNat]'(by omega)).wS) (fperm% hMemI2)
                  fsteps_straight; apply vkab_wp_ld64_eq hMemI2 ldcp
                  fsteps_straight; apply vkab_wp_ld64_eq hMemI2 lscp
                  fsteps_straight; apply vkab_wp_ld64_eq hMemI2 lx
                  fsteps_straight; apply vkab_wp_store64 s0
                  fsteps_straight; apply vkab_wp_ld64_eq h1 ldcp
                  fsteps_straight; apply vkab_wp_ld64_eq h1 lscp
                  fsteps_straight; apply vkab_wp_ld64_eq h1 ly
                  fsteps_straight; apply vkab_wp_store64 s1
                  fsteps_straight; apply vkab_wp_ld64_eq h2 ldcp
                  fsteps_straight; apply vkab_wp_ld64_eq h2 lscp
                  fsteps_straight; apply vkab_wp_ld64_eq h2 lz
                  fsteps_straight; apply vkab_wp_store64 s2
                  fsteps_straight; apply vkab_wp_ld64_eq h3 ldcp
                  fsteps_straight; apply vkab_wp_ld64_eq h3 lscp
                  fsteps_straight; apply vkab_wp_ld64_eq h3 lw
                  fsteps_straight; apply vkab_wp_store64 s3; fsteps_straight; fjump
                  · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                  · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega, by fperm h4⟩
                · fsteps_straight
                  floop_inv
                    (inv := fun (i, ()) ml3 => i.toNat ≤ sh.hdr.nKnots ∧ (QSlots ⋆ Eq mR) ml3)
                    (μ := fun (i, ()) => sh.hdr.nKnots - i.toNat)
                  · fjump; exact ⟨Nat.zero_le _, hMemI2⟩
                  · rename_i ml3 ih hiLe hMemI3
                    fsteps_straight; fguard => hiLt _
                    · rw [vkab_bv64_ofNat_toNat hnk] at hiLt
                      have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                      rcases hKnots i.toNat (by omega) with ⟨_, _, lu, lm⟩
                      rw [← vkab_bv64_mul_off skp i 16] at lu lm
                      obtain ⟨s0, s1, h1, h2⟩ := vkab_w64_store2_at hiLt
                        (BitVec.ofInt 64 (sh.knots[i.toNat]'(by omega)).uS)
                        (BitVec.ofNat 64 (sh.knots[i.toNat]'(by omega)).mult) (fperm% hMemI3)
                      fsteps_straight; apply vkab_wp_ld64_eq hMemI3 ldkp
                      fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lskp
                      fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lu
                      fsteps_straight; apply vkab_wp_store64 s0
                      fsteps_straight; apply vkab_wp_ld64_eq h1 ldkp
                      fsteps_straight; apply vkab_wp_ld64_eq h1 lskp
                      fsteps_straight; apply vkab_wp_ld64_eq h1 lm
                      fsteps_straight; apply vkab_wp_store64 s1; fsteps_straight; fjump
                      · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                      · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega,
                          by fperm h2⟩
                    · fsteps_straight
                      floop_inv
                        (inv := fun (i, ()) ml4 =>
                          i.toNat ≤ sh.hdr.nPcurvePts ∧ (QSlots ⋆ Eq mR) ml4)
                        (μ := fun (i, ()) => sh.hdr.nPcurvePts - i.toNat)
                      · fjump; exact ⟨Nat.zero_le _, hMemI3⟩
                      · rename_i ml4 ih hiLe hMemI4
                        fsteps_straight; fguard => hiLt _
                        · rw [vkab_bv64_ofNat_toNat hnp2] at hiLt
                          have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                          rcases hPt2s i.toNat (by omega) with ⟨_, _, lu, lv⟩
                          rw [← vkab_bv64_mul_off sp2p i 16] at lu lv
                          obtain ⟨s0, s1, h1, h2⟩ := vkab_w64_store2_at hiLt
                            (BitVec.ofInt 64 (sh.pcurvePts[i.toNat]'(by omega)).uS)
                            (BitVec.ofInt 64 (sh.pcurvePts[i.toNat]'(by omega)).vS) (fperm% hMemI4)
                          fsteps_straight; apply vkab_wp_ld64_eq hMemI4 ldp2p
                          fsteps_straight; apply vkab_wp_ld64_eq hMemI4 lsp2p
                          fsteps_straight; apply vkab_wp_ld64_eq hMemI4 lu
                          fsteps_straight; apply vkab_wp_store64 s0
                          fsteps_straight; apply vkab_wp_ld64_eq h1 ldp2p
                          fsteps_straight; apply vkab_wp_ld64_eq h1 lsp2p
                          fsteps_straight; apply vkab_wp_ld64_eq h1 lv
                          fsteps_straight; apply vkab_wp_store64 s1; fsteps_straight; fjump
                          · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                          · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega,
                              by fperm h2⟩
                        · fsteps_straight
                          floop_inv
                            (inv := fun (i, ()) ml5 =>
                              i.toNat ≤ sh.hdr.nPcurves ∧ (QSlots ⋆ Eq mR) ml5)
                            (μ := fun (i, ()) => sh.hdr.nPcurves - i.toNat)
                          · fjump; exact ⟨Nat.zero_le _, hMemI4⟩
                          · rename_i ml5 ih hiLe hMemI5
                            fsteps_straight; fguard => hiLt _
                            · rw [vkab_bv64_ofNat_toNat hnpc] at hiLt
                              have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                              let pc := sh.pcurves[i.toNat]'(by omega)
                              rcases hPcs i.toNat (by omega) with
                                ⟨_, _, _, _, _, _, l0, l1, l2, l3, l4, l5⟩
                              rw [← vkab_bv64_mul_off spcp i 32] at l0 l1 l2 l3 l4 l5
                              obtain ⟨s0, s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, h7⟩ :=
                                vkab_pcurve_store_all hiLt (BitVec.ofNat 32 pc.faceId)
                                  (BitVec.ofNat 32 pc.deg) (BitVec.ofNat 32 pc.ptStart)
                                  (BitVec.ofNat 32 pc.ptCnt) (BitVec.ofNat 32 pc.knotStart)
                                  (BitVec.ofNat 32 pc.knotCnt) 0#64 (fperm% hMemI5)
                              fsteps_straight; apply vkab_wp_ld64_eq hMemI5 ldpcp
                              fsteps_straight; apply vkab_wp_ld64_eq hMemI5 lspcp
                              fsteps_straight; apply vkab_wp_ld32_eq hMemI5 l0
                              fsteps_straight; apply vkab_wp_store32 s0
                              fsteps_straight; apply vkab_wp_ld64_eq h1 ldpcp
                              fsteps_straight; apply vkab_wp_ld64_eq h1 lspcp
                              fsteps_straight; apply vkab_wp_ld32_eq h1 l1
                              fsteps_straight; apply vkab_wp_store32 s1
                              fsteps_straight; apply vkab_wp_ld64_eq h2 ldpcp
                              fsteps_straight; apply vkab_wp_ld64_eq h2 lspcp
                              fsteps_straight; apply vkab_wp_ld32_eq h2 l2
                              fsteps_straight; apply vkab_wp_store32 s2
                              fsteps_straight; apply vkab_wp_ld64_eq h3 ldpcp
                              fsteps_straight; apply vkab_wp_ld64_eq h3 lspcp
                              fsteps_straight; apply vkab_wp_ld32_eq h3 l3
                              fsteps_straight; apply vkab_wp_store32 s3
                              fsteps_straight; apply vkab_wp_ld64_eq h4 ldpcp
                              fsteps_straight; apply vkab_wp_ld64_eq h4 lspcp
                              fsteps_straight; apply vkab_wp_ld32_eq h4 l4
                              fsteps_straight; apply vkab_wp_store32 s4
                              fsteps_straight; apply vkab_wp_ld64_eq h5 ldpcp
                              fsteps_straight; apply vkab_wp_ld64_eq h5 lspcp
                              fsteps_straight; apply vkab_wp_ld32_eq h5 l5
                              fsteps_straight; apply vkab_wp_store32 s5
                              fsteps_straight; apply vkab_wp_ld64_eq h6 ldpcp
                              fsteps_straight; apply vkab_wp_store64_arg s6; dsimp only [Arg.val]
                              fsteps_straight; fjump
                              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                              · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega,
                                  by fperm h7⟩
                            · fsteps_straight
                              floop_inv
                                (inv := fun (i, ()) ml6 =>
                                  i.toNat ≤ sh.hdr.nEdges ∧ (QSlots ⋆ Eq mR) ml6)
                                (μ := fun (i, ()) => sh.hdr.nEdges - i.toNat)
                              · fjump; exact ⟨Nat.zero_le _, hMemI5⟩
                              · rename_i ml6 ih hiLe hMemI6
                                fsteps_straight; fguard => hiLt _
                                · rw [vkab_bv64_ofNat_toNat hne] at hiLt
                                  have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                                  let ed := sh.edges[i.toNat]'(by omega)
                                  rcases hEds i.toNat (by omega) with
                                    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                                     _, _, _, _, _, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11,
                                     l12, lx0, lx1, lx2, lx3, lx4, lx5, lx6, lx7, lx8, lp0, lp1⟩
                                  have hSO := vkab_bv64_mul_off sep i 144
                                  rw [← hSO] at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12
                                  rw [← hSO] at lx0 lx1 lx2 lx3 lx4 lx5 lx6 lx7 lx8 lp0 lp1
                                  obtain ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
                                    s13⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h14⟩⟩
                                    := vkab_edge_store_u32 hiLt (BitVec.truncate 32 i)
                                      (BitVec.ofNat 32 ed.curveKind) (BitVec.ofNat 32 ed.vStart)
                                      (BitVec.ofNat 32 ed.vEnd) (BitVec.ofNat 32 ed.hePos)
                                      (BitVec.ofNat 32 ed.heNeg) (BitVec.ofNat 32 ed.bsDeg)
                                      (BitVec.ofNat 32 ed.bsCtrlSt) (BitVec.ofNat 32 ed.bsCtrlCnt)
                                      (BitVec.ofNat 32 ed.bsKnotSt) (BitVec.ofNat 32 ed.bsKnotCnt)
                                      (BitVec.ofNat 32 ed.pcStart) (BitVec.ofNat 32 ed.pcCnt) 0#32
                                      (fperm% hMemI6)
                                  obtain ⟨⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩,
                                    ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩⟩ :=
                                    vkab_edge_store_u64 hiLt (BitVec.ofInt 64 ed.frame.orig.xS)
                                      (BitVec.ofInt 64 ed.frame.orig.yS)
                                      (BitVec.ofInt 64 ed.frame.orig.zS)
                                      (BitVec.ofInt 64 ed.frame.ax.xS)
                                      (BitVec.ofInt 64 ed.frame.ax.yS)
                                      (BitVec.ofInt 64 ed.frame.ax.zS)
                                      (BitVec.ofInt 64 ed.frame.refDir.xS)
                                      (BitVec.ofInt 64 ed.frame.refDir.yS)
                                      (BitVec.ofInt 64 ed.frame.refDir.zS)
                                      (BitVec.ofNat 64 ed.param0S) (BitVec.ofNat 64 ed.param1S) h14
                                  fsteps_straight; apply vkab_wp_ld64_eq hMemI6 lsep
                                  fsteps_straight; apply vkab_wp_ld64_eq hMemI6 ldep
                                  fsteps_straight; apply vkab_wp_store32 s0
                                  fsteps_straight; apply vkab_wp_ld32_eq h1 l1
                                  fsteps_straight; apply vkab_wp_store32 s1
                                  fsteps_straight; apply vkab_wp_ld32_eq h2 l2
                                  fsteps_straight; apply vkab_wp_store32 s2
                                  fsteps_straight; apply vkab_wp_ld32_eq h3 l3
                                  fsteps_straight; apply vkab_wp_store32 s3
                                  fsteps_straight; apply vkab_wp_ld32_eq h4 l4
                                  fsteps_straight; apply vkab_wp_store32 s4
                                  fsteps_straight; apply vkab_wp_ld32_eq h5 l5
                                  fsteps_straight; apply vkab_wp_store32 s5
                                  fsteps_straight; apply vkab_wp_ld32_eq h6 l6
                                  fsteps_straight; apply vkab_wp_store32 s6
                                  fsteps_straight; apply vkab_wp_ld32_eq h7 l7
                                  fsteps_straight; apply vkab_wp_store32 s7
                                  fsteps_straight; apply vkab_wp_ld32_eq h8 l8
                                  fsteps_straight; apply vkab_wp_store32 s8
                                  fsteps_straight; apply vkab_wp_ld32_eq h9 l9
                                  fsteps_straight; apply vkab_wp_store32 s9
                                  fsteps_straight; apply vkab_wp_ld32_eq h10 l10
                                  fsteps_straight; apply vkab_wp_store32 s10
                                  fsteps_straight; apply vkab_wp_ld32_eq h11 l11
                                  fsteps_straight; apply vkab_wp_store32 s11
                                  fsteps_straight; apply vkab_wp_ld32_eq h12 l12
                                  fsteps_straight; apply vkab_wp_store32 s12
                                  fsteps_straight; apply vkab_wp_store32_arg s13
                                  dsimp only [Arg.val]
                                  fsteps_straight; apply vkab_wp_ld64_eq (fperm% h14) lx0
                                  fsteps_straight; apply vkab_wp_store64 q0
                                  fsteps_straight; apply vkab_wp_ld64_eq k1 lx1
                                  fsteps_straight; apply vkab_wp_store64 q1
                                  fsteps_straight; apply vkab_wp_ld64_eq k2 lx2
                                  fsteps_straight; apply vkab_wp_store64 q2
                                  fsteps_straight; apply vkab_wp_ld64_eq k3 lx3
                                  fsteps_straight; apply vkab_wp_store64 q3
                                  fsteps_straight; apply vkab_wp_ld64_eq k4 lx4
                                  fsteps_straight; apply vkab_wp_store64 q4
                                  fsteps_straight; apply vkab_wp_ld64_eq k5 lx5
                                  fsteps_straight; apply vkab_wp_store64 q5
                                  fsteps_straight; apply vkab_wp_ld64_eq k6 lx6
                                  fsteps_straight; apply vkab_wp_store64 q6
                                  fsteps_straight; apply vkab_wp_ld64_eq k7 lx7
                                  fsteps_straight; apply vkab_wp_store64 q7
                                  fsteps_straight; apply vkab_wp_ld64_eq k8 lx8
                                  fsteps_straight; apply vkab_wp_store64 q8
                                  fsteps_straight; apply vkab_wp_ld64_eq k9 lp0
                                  fsteps_straight; apply vkab_wp_store64 q9
                                  fsteps_straight; apply vkab_wp_ld64_eq k10 lp1
                                  fsteps_straight; apply vkab_wp_store64 q10
                                  fsteps_straight; fjump
                                  · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                                  · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega,
                                      by fperm k11⟩
                                · exact hHold.val 1#64 ml6
                                    (fun _ => ⟨rfl, QSlots, vkab_thaw_eq hRm hMemI6⟩)
                                    (fun hNo => absurd hFits hNo)
        · intro _J4 _hJ4; fsteps_straight; fguard => hPos _
          · have hp := vkab_nat_pos_of_bv_gt0 hnpc hPos
            have := hspcpNe (by omega); have := hdpcpNe hp
            fsteps_straight; apply vkab_wp_ld64_eq hMem0 lspcp; fsteps_straight; fguard => _ _
            fsteps_straight; apply vkab_wp_ld64_eq hMem0 ldpcp; fsteps_straight; fguard => _ _
            fsteps_straight; fjump; rfl
          · fsteps_straight; fjump; rfl
      · intro _J3 _hJ3; fsteps_straight; fguard => hPos _
        · have hp := vkab_nat_pos_of_bv_gt0 hnp2 hPos
          have := hsp2pNe (by omega); have := hdp2pNe hp
          fsteps_straight; apply vkab_wp_ld64_eq hMem0 lsp2p; fsteps_straight; fguard => _ _
          fsteps_straight; apply vkab_wp_ld64_eq hMem0 ldp2p; fsteps_straight; fguard => _ _
          fsteps_straight; fjump; rfl
        · fsteps_straight; fjump; rfl
    · intro _J2 _hJ2; fsteps_straight; fguard => hPos _
      · have hp := vkab_nat_pos_of_bv_gt0 hnk hPos
        have := hskpNe (by omega); have := hdkpNe hp
        fsteps_straight; apply vkab_wp_ld64_eq hMem0 lskp; fsteps_straight; fguard => _ _
        fsteps_straight; apply vkab_wp_ld64_eq hMem0 ldkp; fsteps_straight; fguard => _ _
        fsteps_straight; fjump; rfl
      · fsteps_straight; fjump; rfl
  · intro _J1 _hJ1; fsteps_straight; fguard => hPos _
    · have hp := vkab_nat_pos_of_bv_gt0 hnc hPos
      have := hscpNe (by omega); have := hdcpNe hp
      fsteps_straight; apply vkab_wp_ld64_eq hMem0 lscp; fsteps_straight; fguard => _ _
      fsteps_straight; apply vkab_wp_ld64_eq hMem0 ldcp; fsteps_straight; fguard => _ _
      fsteps_straight; fjump; rfl
    · fsteps_straight; fjump; rfl

#assert_std3 vkab_pack_step_v3_geom_wp

/-! ## 3. Function `24`: `brep_vkab_pack_step_v3_desc_wp` -/

private theorem vkab_shell_store_all {base i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (v0 v1 v2 v3 v4 v5 : BitVec 32) (v6 : BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepShellSlots base n ⋆ (P ⋆ Eq mR)) m) :
    let p := base + i * 32#64
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 16#64) v4; let m6 := storeMem m5 i32 (p + 20#64) v5
    let m7 := storeMem m6 i64 (p + 24#64) v6
    storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
    storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
    storeOk m6 i64 (p + 24#64) ∧
    ((VkabStepShellSlots base n ⋆ P) ⋆ Eq mR) m1 ∧
    ((VkabStepShellSlots base n ⋆ P) ⋆ Eq mR) m2 ∧
    ((VkabStepShellSlots base n ⋆ P) ⋆ Eq mR) m3 ∧
    ((VkabStepShellSlots base n ⋆ P) ⋆ Eq mR) m4 ∧
    ((VkabStepShellSlots base n ⋆ P) ⋆ Eq mR) m5 ∧
    ((VkabStepShellSlots base n ⋆ P) ⋆ Eq mR) m6 ∧
    (VkabStepShellSlots base n ⋆ (P ⋆ Eq mR)) m7 := by
  rw [vkab_shellSlots_eq_pcurve] at hm
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, h7⟩ :=
    vkab_pcurve_store_all hi v0 v1 v2 v3 v4 v5 v6 hm
  rw [← vkab_shellSlots_eq_pcurve] at h1 h2 h3 h4 h5 h6 h7
  exact ⟨s0, s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, h7⟩

/-- 24. `brep_vkab_pack_step_v3_desc_wp` (pack verified watertight shell into `BrepStepV3Desc`). -/
public theorem vkab_pack_step_v3_desc_wp (Γ : Env)
    (hWt : Γ.Has "brep_vkab_check_shell_watertight" vkabCheckShellWatertightSpec)
    (hGeom : Γ.Has "brep_vkab_pack_step_v3_geom" vkabPackStepV3GeomSpec) :
    ∀ xs m Q X, vkabPackStepV3DescSpec xs m Q X →
      Func.wp Γ brep_vkab_pack_step_v3_desc.body xs m Q X := by
  dsimp [brep_vkab_pack_step_v3_desc]
  rintro ⟨hdrPtr, bufsPtr, sbPtr, stepFlags, descPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_vkab_pack_step_v3_desc_body
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨hhNe, hbNe, hsbNe, hdNe, sh, srcCaps, dstCaps, R, hHdr0, hBufs0, hRRo, hTgt, hQ⟩
  · rcases hNull with rfl | rfl | rfl | rfl
    · fsteps_straight; fguard => _ _; · exact hQ
      fsteps_straight; fguard => _ _; · exact hQ
      fsteps_straight; fguard => _ _; · exact hQ
      fsteps_straight; apply wp_call_of_spec; apply hWt
      dsimp only [vals, Arg.val, vkabCheckShellWatertightSpec]
      left; refine ⟨Or.inl rfl, ?_⟩; fsteps_straight; fguard => _ _; exact hQ
    · fsteps_straight; fguard => _ _; · exact hQ
      fsteps_straight; fguard => _ _; · exact hQ
      fsteps_straight; fguard => _ _; · exact hQ
      fsteps_straight; apply wp_call_of_spec; apply hWt
      dsimp only [vals, Arg.val, vkabCheckShellWatertightSpec]
      left; refine ⟨Or.inr rfl, ?_⟩; fsteps_straight; fguard => _ _; exact hQ
    · fsteps_straight; fguard => _ _; exact hQ
    · fsteps_straight; fguard => _ _; · exact hQ
      fsteps_straight; fguard => _ _; exact hQ
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (rc = 1#64 → stepFlags.toNat ≤ vkabStepMaxFlags ∧ VkabShellWatertight sh ∧
        VkabShellCapsFit sh.hdr srcCaps ∧ VkabStepV3BufCapsFit sh.hdr dstCaps ∧
        ∃ Q' : Mem 64 → Prop, (Q' ⋆ R) m') →
      ((¬ VkabShellCapsFit sh.hdr srcCaps ∨ ¬ VkabStepV3BufCapsFit sh.hdr dstCaps) → rc ≠ 1#64) →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF6 : VkabHold (∀ mx, Q (6#64, ()) mx) := ⟨fun mx =>
    hHold.val 6#64 mx (Or.inr (Or.inr rfl)) (fun h => nomatch h) (fun _ h => nomatch h)⟩
  have hF5 : VkabHold (∀ mx, Q (5#64, ()) mx) := ⟨fun mx =>
    hHold.val 5#64 mx (Or.inr (Or.inl rfl)) (fun h => nomatch h) (fun _ h => nomatch h)⟩
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; fguard => _ hFlLe; · exact hF6.val m
  have hFl3 : stepFlags.toNat ≤ vkabStepMaxFlags := by unfold vkabStepMaxFlags; exact hFlLe
  fsteps_straight; apply wp_call_of_spec; apply hWt
  dsimp only [vals, Arg.val, vkabCheckShellWatertightSpec]
  right; refine ⟨hhNe, hbNe, sh, srcCaps, hHdr0, hBufs0, fun rc hDisj hIff _ => ?_⟩
  fsteps_straight; fguard => hNe1 hEq1
  · rcases hDisj with rfl | rfl | rfl
    · exact absurd rfl hNe1
    · exact hF5.val m
    · exact hF6.val m
  obtain ⟨hWtOk, hSrcFit⟩ := hIff.mp hEq1
  have hHdrKeep := hHdr0
  rcases hTgt with ⟨dvp, dcp, dkp, dp2p, dpcp, dep, dhp, dlp, dfp, dshp, dsop,
    hdvpNe, hdepNe, hdhpNe, hdlpNe, hdfpNe, hdshpNe, hdsopNe, hdcpNe, hdkpNe, hdp2pNe, hdpcpNe,
    hvC, hcC, hkC, hp2C, hpcC, heC, hhC, hlC, hfC, hshC, hsoC,
    ldvp0, lvc0, ldcp0, lcc0, ldkp0, lkc0, ldp2p0, lp2c0, ldpcp0, lpcc0, ldep0, lec0,
    ldhp0, lhc0, ldlp0, llc0, ldfp0, lfc0, ldshp0, lshc0, ldsop0, lsoc0, hOnAllFit⟩
  rcases hHdr0 with ⟨_, _, _, _, _, _, _, hnh, hnl, hnf, hnsh, hnsol, _, _,
    _, _, _, _, _, _, _, lnh0, lnl0, lnf0, lnsh0, lnsol0, _, _⟩
  fsteps_straight; apply vkab_wp_load64 lnh0; fsteps_straight; apply vkab_wp_load64 lnl0
  fsteps_straight; apply vkab_wp_load64 lnf0; fsteps_straight; apply vkab_wp_load64 lnsh0
  fsteps_straight; apply vkab_wp_load64 lnsol0
  fsteps_straight; apply vkab_wp_load64 lhc0; fsteps_straight; fguard => _ hCH; · exact hF5.val m
  fsteps_straight; apply vkab_wp_load64 llc0; fsteps_straight; fguard => _ hCL; · exact hF5.val m
  fsteps_straight; apply vkab_wp_load64 lfc0; fsteps_straight; fguard => _ hCF; · exact hF5.val m
  fsteps_straight; apply vkab_wp_load64 lshc0; fsteps_straight; fguard => _ hCSh; · exact hF5.val m
  fsteps_straight; apply vkab_wp_load64 lsoc0; fsteps_straight; fguard => _ hCSo; · exact hF5.val m
  have hTopoFit : sh.hdr.nHes ≤ dstCaps.hesCap ∧ sh.hdr.nLoops ≤ dstCaps.loopsCap ∧
      sh.hdr.nFaces ≤ dstCaps.facesCap ∧ sh.hdr.nShells ≤ dstCaps.shellsCap ∧
      sh.hdr.nSolids ≤ dstCaps.solidsCap :=
    ⟨vkab_nat_le_of_bv_le hnh hhC hCH, vkab_nat_le_of_bv_le hnl hlC hCL,
     vkab_nat_le_of_bv_le hnf hfC hCF, vkab_nat_le_of_bv_le hnsh hshC hCSh,
     vkab_nat_le_of_bv_le hnsol hsoC hCSo⟩
  fsteps_straight; apply vkab_wp_load64 ldhp0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 ldlp0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 ldfp0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 ldshp0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 ldsop0; fsteps_straight; fguard => _ _
  let QTopo := VkabU32x8Slots dhp sh.hdr.nHes ⋆ VkabU32x4Slots dlp sh.hdr.nLoops ⋆
    VkabStepFaceSlots dfp sh.hdr.nFaces ⋆ VkabStepShellSlots dshp sh.hdr.nShells ⋆
    VkabU32x4Slots dsop sh.hdr.nSolids ⋆ VkabStepV3DescSlot descPtr
  let RTopo := QTopo ⋆ R
  fsteps_straight; apply wp_call_of_spec; apply hGeom
  dsimp only [vals, Arg.val, vkabPackStepV3GeomSpec]
  refine ⟨sh, srcCaps, dstCaps.vertsCap, dstCaps.ctrlCap, dstCaps.knotsCap, dstCaps.pcurvePtCap,
    dstCaps.pcurvesCap, dstCaps.edgesCap, RTopo, hHdrKeep, hBufs0, ?_, hWtOk.1, hSrcFit, ?_, ?_⟩
  · intro mRT hRT; exact vkab_frame_hdr_bufs hRT hRRo
  · refine ⟨dvp, dcp, dkp, dp2p, dpcp, dep, hvC, hcC, hkC, hp2C, hpcC, heC,
      ldvp0, lvc0, ldcp0, lcc0, ldkp0, lkc0, ldp2p0, lp2c0, ldpcp0, lpcc0, ldep0, lec0,
      ⟨hdvpNe, hdepNe, hdcpNe, hdkpNe, hdp2pNe, hdpcpNe⟩, fun hGF => ?_⟩
    have hAllF : VkabStepV3BufCapsFit sh.hdr dstCaps :=
      ⟨hGF.1, hGF.2.1, hGF.2.2.1, hGF.2.2.2.1, hGF.2.2.2.2.1, hGF.2.2.2.2.2,
       hTopoFit.1, hTopoFit.2.1, hTopoFit.2.2.1, hTopoFit.2.2.2.1, hTopoFit.2.2.2.2⟩
    obtain ⟨hRSb, hMemF⟩ := hOnAllFit hAllF
    refine ⟨fun mRT hRT => ?_, by fperm hMemF⟩
    obtain ⟨m1, mR, hu, hdj, h1, hRm⟩ := sep_iff.mp hRT
    have hEq : (Eq mR ⋆ QTopo) mRT := by
      have h0 : (QTopo ⋆ Eq mR) mRT := sep_iff.mpr ⟨m1, mR, hu, hdj, h1, rfl⟩; fperm h0
    obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _, _⟩ := hRSb mR hRm
    exact ⟨loadVal_frame hEq a1, loadVal_frame hEq a2, loadVal_frame hEq a3,
      loadVal_frame hEq a4, loadVal_frame hEq a5, loadVal_frame hEq a6⟩
  · intro rcG m1 hOnG hOnNoG
    by_cases hGF : sh.hdr.nVerts ≤ dstCaps.vertsCap ∧ sh.hdr.nCtrlPts ≤ dstCaps.ctrlCap ∧
        sh.hdr.nKnots ≤ dstCaps.knotsCap ∧ sh.hdr.nPcurvePts ≤ dstCaps.pcurvePtCap ∧
        sh.hdr.nPcurves ≤ dstCaps.pcurvesCap ∧ sh.hdr.nEdges ≤ dstCaps.edgesCap
    · obtain ⟨rfl, QG, hmG⟩ := hOnG hGF
      have hDstFit : VkabStepV3BufCapsFit sh.hdr dstCaps :=
        ⟨hGF.1, hGF.2.1, hGF.2.2.1, hGF.2.2.2.1, hGF.2.2.2.2.1, hGF.2.2.2.2.2,
         hTopoFit.1, hTopoFit.2.1, hTopoFit.2.2.1, hTopoFit.2.2.2.1, hTopoFit.2.2.2.2⟩
      obtain ⟨hRSb, _⟩ := hOnAllFit hDstFit
      fsteps_straight; fguard => _ _
      let QAll := QG ⋆ QTopo
      obtain ⟨mA, mR, huR, hdjR, hQA, hRm⟩ := sep_iff.mp (fperm% hmG : (QAll ⋆ R) m1)
      have hMem1 : (QAll ⋆ Eq mR) m1 := sep_iff.mpr ⟨mA, mR, huR, hdjR, hQA, rfl⟩
      obtain ⟨ldvp, ldcp, ldkp, ldp2p, ldpcp, ldep, ldhp, ldlp, ldfp, ldshp, ldsop⟩ := hRSb mR hRm
      obtain ⟨hHdrR, hBufsR⟩ := hRRo mR hRm
      obtain ⟨lnv, lnc, lnk, lnp2, lnpc, lne, lcs⟩ := vkab_hdr_desc_ro hHdrR
      obtain ⟨ssp, shp, slp, sfp, sshp, ssop, lssp, lshp, lslp, lsfp, lsshp, lssop,
        hls, hlh, hll, hlf, hlsh, hlsol, hSurfs, hHes, hLps, hFcs, hShs, hSols⟩ :=
        vkab_bufs_desc_ro hBufsR hSrcFit
      obtain ⟨_, _, _, _, _, _, hNHm, hNLm, hNFm, hNShm, hNSolm, hFcSu⟩ :=
        vkab_loopsOk_max_bounds hWtOk.1
      clear hHdrKeep hBufs0 hRRo hOnAllFit hRSb hHdrR hBufsR hmG hOnG hOnNoG hGF hTopoFit
        ldvp0 lvc0 ldcp0 lcc0 ldkp0 lkc0 ldp2p0 lp2c0 ldpcp0 lpcc0 ldep0 lec0
        ldhp0 lhc0 ldlp0 llc0 ldfp0 lfc0 ldshp0 lshc0 ldsop0 lsoc0
        lnh0 lnl0 lnf0 lnsh0 lnsol0 hCH hCL hCF hCSh hCSo
        hvC hcC hkC hp2C hpcC heC hhC hlC hfC hshC hsoC
        hdvpNe hdepNe hdhpNe hdlpNe hdfpNe hdshpNe hdsopNe hdcpNe hdkpNe hdp2pNe hdpcpNe
      fsteps_straight
      floop_inv (inv := fun (i, ()) ml => i.toNat ≤ sh.hdr.nHes ∧ (QAll ⋆ Eq mR) ml)
        (μ := fun (i, ()) => sh.hdr.nHes - i.toNat)
      · fjump; exact ⟨Nat.zero_le _, hMem1⟩
      · rename_i ml ih hiLe hMemI
        fsteps_straight; fguard => hiLt _
        · rw [vkab_bv64_ofNat_toNat hnh] at hiLt
          have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
          let he := sh.hes[i.toNat]'(by omega)
          rcases hHes i.toNat (by omega) with ⟨_, _, _, _, _, _, _, l0, l1, l2, l3, l4, l5, l6⟩
          rw [← vkab_bv64_mul_off shp i 32] at l0 l1 l2 l3 l4 l5 l6
          obtain ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩ :=
            vkab_u32x8_store_all hiLt (BitVec.ofNat 32 he.geomEdgeId) (BitVec.ofNat 32 he.sense)
              (BitVec.ofNat 32 he.loopId) (BitVec.ofNat 32 he.twin) (BitVec.ofNat 32 he.next)
              (BitVec.ofNat 32 he.prev) (BitVec.ofNat 32 he.shellId) 0#32 (fperm% hMemI)
          fsteps_straight; apply vkab_wp_ld64_eq hMemI ldhp
          fsteps_straight; apply vkab_wp_ld64_eq hMemI lshp
          fsteps_straight; apply vkab_wp_ld32_eq hMemI l0; fsteps_straight; apply vkab_wp_store32 s0
          fsteps_straight; apply vkab_wp_ld64_eq h1 ldhp
          fsteps_straight; apply vkab_wp_ld64_eq h1 lshp
          fsteps_straight; apply vkab_wp_ld32_eq h1 l1; fsteps_straight; apply vkab_wp_store32 s1
          fsteps_straight; apply vkab_wp_ld64_eq h2 ldhp
          fsteps_straight; apply vkab_wp_ld64_eq h2 lshp
          fsteps_straight; apply vkab_wp_ld32_eq h2 l2; fsteps_straight; apply vkab_wp_store32 s2
          fsteps_straight; apply vkab_wp_ld64_eq h3 ldhp
          fsteps_straight; apply vkab_wp_ld64_eq h3 lshp
          fsteps_straight; apply vkab_wp_ld32_eq h3 l3; fsteps_straight; apply vkab_wp_store32 s3
          fsteps_straight; apply vkab_wp_ld64_eq h4 ldhp
          fsteps_straight; apply vkab_wp_ld64_eq h4 lshp
          fsteps_straight; apply vkab_wp_ld32_eq h4 l4; fsteps_straight; apply vkab_wp_store32 s4
          fsteps_straight; apply vkab_wp_ld64_eq h5 ldhp
          fsteps_straight; apply vkab_wp_ld64_eq h5 lshp
          fsteps_straight; apply vkab_wp_ld32_eq h5 l5; fsteps_straight; apply vkab_wp_store32 s5
          fsteps_straight; apply vkab_wp_ld64_eq h6 ldhp
          fsteps_straight; apply vkab_wp_ld64_eq h6 lshp
          fsteps_straight; apply vkab_wp_ld32_eq h6 l6; fsteps_straight; apply vkab_wp_store32 s6
          fsteps_straight; apply vkab_wp_ld64_eq h7 ldhp
          fsteps_straight; apply vkab_wp_store32_arg s7; dsimp only [Arg.val]
          fsteps_straight; fjump
          · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
          · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega, by fperm h8⟩
        · fsteps_straight
          floop_inv (inv := fun (i, ()) ml2 => i.toNat ≤ sh.hdr.nLoops ∧ (QAll ⋆ Eq mR) ml2)
            (μ := fun (i, ()) => sh.hdr.nLoops - i.toNat)
          · fjump; exact ⟨Nat.zero_le _, hMemI⟩
          · rename_i ml2 ih hiLe hMemI2
            fsteps_straight; fguard => hiLt _
            · rw [vkab_bv64_ofNat_toNat hnl] at hiLt
              have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
              let lp := sh.loops[i.toNat]'(by omega)
              rcases hLps i.toNat (by omega) with ⟨_, _, _, _, l0, l1, l2, l3⟩
              rw [← vkab_bv64_mul_off slp i 16] at l0 l1 l2 l3
              obtain ⟨⟨s0, s1, s2, s3⟩, ⟨h1, h2, h3, h4⟩⟩ := vkab_u32x4_store_all hiLt
                (BitVec.ofNat 32 lp.heStart) (BitVec.ofNat 32 lp.heCnt)
                (BitVec.ofNat 32 lp.isOuter) (BitVec.ofNat 32 lp.faceId) (fperm% hMemI2)
              fsteps_straight; apply vkab_wp_ld64_eq hMemI2 ldlp
              fsteps_straight; apply vkab_wp_ld64_eq hMemI2 lslp
              fsteps_straight; apply vkab_wp_ld32_eq hMemI2 l0
              fsteps_straight; apply vkab_wp_store32 s0
              fsteps_straight; apply vkab_wp_ld64_eq h1 ldlp
              fsteps_straight; apply vkab_wp_ld64_eq h1 lslp
              fsteps_straight; apply vkab_wp_ld32_eq h1 l1
              fsteps_straight; apply vkab_wp_store32 s1
              fsteps_straight; apply vkab_wp_ld64_eq h2 ldlp
              fsteps_straight; apply vkab_wp_ld64_eq h2 lslp
              fsteps_straight; apply vkab_wp_ld32_eq h2 l2
              fsteps_straight; apply vkab_wp_store32 s2
              fsteps_straight; apply vkab_wp_ld64_eq h3 ldlp
              fsteps_straight; apply vkab_wp_ld64_eq h3 lslp
              fsteps_straight; apply vkab_wp_ld32_eq h3 l3
              fsteps_straight; apply vkab_wp_store32 s3; fsteps_straight; fjump
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
              · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega, by fperm h4⟩
            · fsteps_straight
              apply wp_join_group (ts := [i64]) (P := fun (_, ()) mx => ml2 = mx)
              · rintro _Jcm ⟨coneMax, ⟨⟩⟩ _ rfl
                fsteps_straight; apply vkab_wp_ld64_eq hMemI2 lcs; fsteps_straight
                floop_inv (inv := fun (i, ()) ml3 => i.toNat ≤ sh.hdr.nFaces ∧ (QAll ⋆ Eq mR) ml3)
                  (μ := fun (i, ()) => sh.hdr.nFaces - i.toNat)
                · fjump; exact ⟨Nat.zero_le _, hMemI2⟩
                · rename_i ml3 ih hiLe hMemI3
                  fsteps_straight; fguard => hiLt _
                  · rw [vkab_bv64_ofNat_toNat hnf] at hiLt
                    have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                    let sf := sh.faces[i.toNat]'(by omega)
                    have hSuLt : sf.surfId < sh.surfs.length :=
                      hls.symm ▸ hFcSu i.toNat (by omega)
                    let su := sh.surfs[sf.surfId]'hSuLt
                    rcases hFcs i.toNat (by omega) with
                      ⟨_, _, hSu64, _, _, _, _, _, _, lFSh, lFSu, lFOr, lFLs, lFLc, lFCr, lFCs⟩
                    rw [← vkab_bv64_mul_off sfp i 64] at lFSh lFSu lFOr lFLs lFLc lFCr lFCs
                    obtain ⟨lSK, lCx, lCy, lCz, lUx, lUy, lUz, lWx, lWy, lWz, lR1, lR2⟩ :=
                      vkab_surf_pack_ro (hSurfs sf.surfId hSuLt)
                    have hSuOff : ssp + BitVec.ofNat 64 sf.surfId * 128#64 =
                        ssp + BitVec.ofNat 64 (128 * sf.surfId) := by
                      rw [vkab_bv64_mul_off, vkab_bv64_ofNat_toNat hSu64]
                    rw [← hSuOff] at lSK lCx lCy lCz lUx lUy lUz lWx lWy lWz lR1 lR2
                    fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lsfp
                    fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lssp
                    fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lFSu
                    fsteps_straight; apply vkab_wp_ld64_eq hMemI3 ldfp
                    fsteps_straight; apply vkab_wp_ld32_eq hMemI3 lSK
                    apply wp_join_group (ts := [i32, i64, i64])
                      (P := fun (_, _, _, ()) mx => ml3 = mx)
                    · rintro _Jsk ⟨sk, rmaj, rmin, ⟨⟩⟩ _ rfl
                      obtain ⟨⟨s0, s1, s2, s3, s4, s5⟩, ⟨h1, h3, h4, h5, h6⟩⟩ :=
                        vkab_face_store_u32 hiLt (BitVec.truncate 32 i)
                          (BitVec.truncate 32 (BitVec.ofNat 64 sf.shellId)) sk
                          (BitVec.truncate 32 (BitVec.ofNat 64 sf.orient))
                          (BitVec.truncate 32 (BitVec.ofNat 64 sf.loopStart))
                          (BitVec.truncate 32 (BitVec.ofNat 64 sf.loopCnt)) (fperm% hMemI3)
                      obtain ⟨⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩,
                        ⟨k1, k2, k3, k4, k5, k6, k7, k8, k13⟩⟩ := vkab_face_store_u64 hiLt
                          (BitVec.ofInt 64 su.cx * BitVec.ofNat 64 sh.hdr.coordScale)
                          (BitVec.ofInt 64 su.cy * BitVec.ofNat 64 sh.hdr.coordScale)
                          (BitVec.ofInt 64 su.cz * BitVec.ofNat 64 sh.hdr.coordScale)
                          (BitVec.ofInt 64 su.wx) (BitVec.ofInt 64 su.wy) (BitVec.ofInt 64 su.wz)
                          (BitVec.ofInt 64 su.ux) (BitVec.ofInt 64 su.uy) (BitVec.ofInt 64 su.uz)
                          rmaj rmin 0#64 0#64 h6
                      fsteps_straight; apply vkab_wp_store32 s0
                      fsteps_straight; apply vkab_wp_ld64_eq h1 lFSh
                      fsteps_straight; apply vkab_wp_store32 s1
                      fsteps_straight; apply vkab_wp_store32 s2
                      fsteps_straight; apply vkab_wp_ld64_eq h3 lFOr
                      fsteps_straight; apply vkab_wp_store32 s3
                      fsteps_straight; apply vkab_wp_ld64_eq h4 lFLs
                      fsteps_straight; apply vkab_wp_store32 s4
                      fsteps_straight; apply vkab_wp_ld64_eq h5 lFLc
                      fsteps_straight; apply vkab_wp_store32 s5
                      fsteps_straight; apply vkab_wp_ld64_eq (fperm% h6) lCx
                      fsteps_straight; apply vkab_wp_store64 q0
                      fsteps_straight; apply vkab_wp_ld64_eq k1 lCy
                      fsteps_straight; apply vkab_wp_store64 q1
                      fsteps_straight; apply vkab_wp_ld64_eq k2 lCz
                      fsteps_straight; apply vkab_wp_store64 q2
                      fsteps_straight; apply vkab_wp_ld64_eq k3 lWx
                      fsteps_straight; apply vkab_wp_store64 q3
                      fsteps_straight; apply vkab_wp_ld64_eq k4 lWy
                      fsteps_straight; apply vkab_wp_store64 q4
                      fsteps_straight; apply vkab_wp_ld64_eq k5 lWz
                      fsteps_straight; apply vkab_wp_store64 q5
                      fsteps_straight; apply vkab_wp_ld64_eq k6 lUx
                      fsteps_straight; apply vkab_wp_store64 q6
                      fsteps_straight; apply vkab_wp_ld64_eq k7 lUy
                      fsteps_straight; apply vkab_wp_store64 q7
                      fsteps_straight; apply vkab_wp_ld64_eq k8 lUz
                      fsteps_straight; apply vkab_wp_store64 q8
                      fsteps_straight; apply vkab_wp_store64 q9
                      fsteps_straight; apply vkab_wp_store64 q10
                      fsteps_straight; apply vkab_wp_store64_arg q11; dsimp only [Arg.val]
                      fsteps_straight; apply vkab_wp_store64_arg q12; dsimp only [Arg.val]
                      fsteps_straight; fjump
                      · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                      · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega,
                          by fperm k13⟩
                    · intro _Jsk _hJsk; fsteps_straight; fguard => _ _
                      · fsteps_straight; fjump; rfl
                      · fsteps_straight; fguard => _ _
                        · fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lR1
                          fsteps_straight; fjump; rfl
                        · fsteps_straight; fguard => _ _
                          · fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lR1
                            fsteps_straight; fjump; rfl
                          · fsteps_straight; fguard => _ _
                            · fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lFCr
                              fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lFCs
                              fsteps_straight; fguard => _ _; · exact hF6.val ml3
                              fsteps_straight; fguard => _ _; · exact hF6.val ml3
                              fsteps_straight; fjump; rfl
                            · fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lR1
                              fsteps_straight; apply vkab_wp_ld64_eq hMemI3 lR2
                              fsteps_straight; fjump; rfl
                  · fsteps_straight
                    floop_inv
                      (inv := fun (i, ()) ml4 => i.toNat ≤ sh.hdr.nShells ∧ (QAll ⋆ Eq mR) ml4)
                      (μ := fun (i, ()) => sh.hdr.nShells - i.toNat)
                    · fjump; exact ⟨Nat.zero_le _, hMemI3⟩
                    · rename_i ml4 ih hiLe hMemI4
                      fsteps_straight; fguard => hiLt _
                      · rw [vkab_bv64_ofNat_toNat hnsh] at hiLt
                        have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                        let sc := sh.shells[i.toNat]'(by omega)
                        rcases hShs i.toNat (by omega) with ⟨_, _, _, _, _, l0, l1, l2, l3, l4⟩
                        rw [← vkab_bv64_mul_off sshp i 32] at l0 l1 l2 l3 l4
                        obtain ⟨s0, s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, h7⟩ :=
                          vkab_shell_store_all hiLt (BitVec.ofNat 32 sc.shellId)
                            (BitVec.ofNat 32 sc.solidId) (BitVec.ofNat 32 sc.isVoid)
                            (BitVec.ofNat 32 sc.faceStart) (BitVec.ofNat 32 sc.faceCnt)
                            0#32 0#64 (fperm% hMemI4)
                        fsteps_straight; apply vkab_wp_ld64_eq hMemI4 ldshp
                        fsteps_straight; apply vkab_wp_ld64_eq hMemI4 lsshp
                        fsteps_straight; apply vkab_wp_ld32_eq hMemI4 l0
                        fsteps_straight; apply vkab_wp_store32 s0
                        fsteps_straight; apply vkab_wp_ld64_eq h1 ldshp
                        fsteps_straight; apply vkab_wp_ld64_eq h1 lsshp
                        fsteps_straight; apply vkab_wp_ld32_eq h1 l1
                        fsteps_straight; apply vkab_wp_store32 s1
                        fsteps_straight; apply vkab_wp_ld64_eq h2 ldshp
                        fsteps_straight; apply vkab_wp_ld64_eq h2 lsshp
                        fsteps_straight; apply vkab_wp_ld32_eq h2 l2
                        fsteps_straight; apply vkab_wp_store32 s2
                        fsteps_straight; apply vkab_wp_ld64_eq h3 ldshp
                        fsteps_straight; apply vkab_wp_ld64_eq h3 lsshp
                        fsteps_straight; apply vkab_wp_ld32_eq h3 l3
                        fsteps_straight; apply vkab_wp_store32 s3
                        fsteps_straight; apply vkab_wp_ld64_eq h4 ldshp
                        fsteps_straight; apply vkab_wp_ld64_eq h4 lsshp
                        fsteps_straight; apply vkab_wp_ld32_eq h4 l4
                        fsteps_straight; apply vkab_wp_store32 s4
                        fsteps_straight; apply vkab_wp_ld64_eq h5 ldshp
                        fsteps_straight; apply vkab_wp_store32_arg s5; dsimp only [Arg.val]
                        fsteps_straight; apply vkab_wp_ld64_eq h6 ldshp
                        fsteps_straight; apply vkab_wp_store64_arg s6; dsimp only [Arg.val]
                        fsteps_straight; fjump
                        · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                        · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega,
                            by fperm h7⟩
                      · fsteps_straight
                        floop_inv
                          (inv := fun (i, ()) ml5 => i.toNat ≤ sh.hdr.nSolids ∧ (QAll ⋆ Eq mR) ml5)
                          (μ := fun (i, ()) => sh.hdr.nSolids - i.toNat)
                        · fjump; exact ⟨Nat.zero_le _, hMemI4⟩
                        · rename_i ml5 ih hiLe hMemI5
                          fsteps_straight; fguard => hiLt _
                          · rw [vkab_bv64_ofNat_toNat hnsol] at hiLt
                            have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                            let so := sh.solids[i.toNat]'(by omega)
                            rcases hSols i.toNat (by omega) with ⟨_, _, _, l0, l1, l2⟩
                            rw [← vkab_bv64_mul_off ssop i 16] at l0 l1 l2
                            obtain ⟨⟨s0, s1, s2, s3⟩, ⟨h1, h2, h3, h4⟩⟩ := vkab_u32x4_store_all hiLt
                              (BitVec.ofNat 32 so.solidId) (BitVec.ofNat 32 so.shellStart)
                              (BitVec.ofNat 32 so.shellCnt) 0#32 (fperm% hMemI5)
                            fsteps_straight; apply vkab_wp_ld64_eq hMemI5 ldsop
                            fsteps_straight; apply vkab_wp_ld64_eq hMemI5 lssop
                            fsteps_straight; apply vkab_wp_ld32_eq hMemI5 l0
                            fsteps_straight; apply vkab_wp_store32 s0
                            fsteps_straight; apply vkab_wp_ld64_eq h1 ldsop
                            fsteps_straight; apply vkab_wp_ld64_eq h1 lssop
                            fsteps_straight; apply vkab_wp_ld32_eq h1 l1
                            fsteps_straight; apply vkab_wp_store32 s1
                            fsteps_straight; apply vkab_wp_ld64_eq h2 ldsop
                            fsteps_straight; apply vkab_wp_ld64_eq h2 lssop
                            fsteps_straight; apply vkab_wp_ld32_eq h2 l2
                            fsteps_straight; apply vkab_wp_store32 s2
                            fsteps_straight; apply vkab_wp_ld64_eq h3 ldsop
                            fsteps_straight; apply vkab_wp_store32_arg s3; dsimp only [Arg.val]
                            fsteps_straight; fjump
                            · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                            · exact ⟨by rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega,
                                by fperm h4⟩
                          · obtain ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩,
                              ⟨m1', m2', m3', m4', m5', m6', m7', m8', m9', m10', m11', m12'⟩⟩ :=
                              vkab_desc_store_lo12 dvp (BitVec.ofNat 64 sh.hdr.nVerts) dcp
                                (BitVec.ofNat 64 sh.hdr.nCtrlPts) dkp
                                (BitVec.ofNat 64 sh.hdr.nKnots) dp2p
                                (BitVec.ofNat 64 sh.hdr.nPcurvePts) dpcp
                                (BitVec.ofNat 64 sh.hdr.nPcurves) dep
                                (BitVec.ofNat 64 sh.hdr.nEdges) (fperm% hMemI5)
                            obtain ⟨⟨d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23⟩,
                              ⟨n2, n4, n6, n8, n12⟩⟩ :=
                              vkab_desc_store_hi12 dhp (BitVec.ofNat 64 sh.hdr.nHes) dlp
                                (BitVec.ofNat 64 sh.hdr.nLoops) dfp
                                (BitVec.ofNat 64 sh.hdr.nFaces) dshp
                                (BitVec.ofNat 64 sh.hdr.nShells) dsop
                                (BitVec.ofNat 64 sh.hdr.nSolids) stepFlags 0#64 m12'
                            fsteps_straight; apply vkab_wp_ld64_eq hMemI5 ldvp
                            fsteps_straight; apply vkab_wp_store64 d0
                            fsteps_straight; apply vkab_wp_ld64_eq m1' lnv
                            fsteps_straight; apply vkab_wp_store64 d1
                            fsteps_straight; apply vkab_wp_ld64_eq m2' ldcp
                            fsteps_straight; apply vkab_wp_store64 d2
                            fsteps_straight; apply vkab_wp_ld64_eq m3' lnc
                            fsteps_straight; apply vkab_wp_store64 d3
                            fsteps_straight; apply vkab_wp_ld64_eq m4' ldkp
                            fsteps_straight; apply vkab_wp_store64 d4
                            fsteps_straight; apply vkab_wp_ld64_eq m5' lnk
                            fsteps_straight; apply vkab_wp_store64 d5
                            fsteps_straight; apply vkab_wp_ld64_eq m6' ldp2p
                            fsteps_straight; apply vkab_wp_store64 d6
                            fsteps_straight; apply vkab_wp_ld64_eq m7' lnp2
                            fsteps_straight; apply vkab_wp_store64 d7
                            fsteps_straight; apply vkab_wp_ld64_eq m8' ldpcp
                            fsteps_straight; apply vkab_wp_store64 d8
                            fsteps_straight; apply vkab_wp_ld64_eq m9' lnpc
                            fsteps_straight; apply vkab_wp_store64 d9
                            fsteps_straight; apply vkab_wp_ld64_eq m10' ldep
                            fsteps_straight; apply vkab_wp_store64 d10
                            fsteps_straight; apply vkab_wp_ld64_eq m11' lne
                            fsteps_straight; apply vkab_wp_store64 d11
                            fsteps_straight; apply vkab_wp_ld64_eq (fperm% m12') ldhp
                            fsteps_straight; apply vkab_wp_store64 d12
                            fsteps_straight; apply vkab_wp_store64 d13
                            fsteps_straight; apply vkab_wp_ld64_eq n2 ldlp
                            fsteps_straight; apply vkab_wp_store64 d14
                            fsteps_straight; apply vkab_wp_store64 d15
                            fsteps_straight; apply vkab_wp_ld64_eq n4 ldfp
                            fsteps_straight; apply vkab_wp_store64 d16
                            fsteps_straight; apply vkab_wp_store64 d17
                            fsteps_straight; apply vkab_wp_ld64_eq n6 ldshp
                            fsteps_straight; apply vkab_wp_store64 d18
                            fsteps_straight; apply vkab_wp_store64 d19
                            fsteps_straight; apply vkab_wp_ld64_eq n8 ldsop
                            fsteps_straight; apply vkab_wp_store64 d20
                            fsteps_straight; apply vkab_wp_store64 d21
                            fsteps_straight; apply vkab_wp_store64 d22
                            fsteps_straight; apply vkab_wp_store64_arg d23; dsimp only [Arg.val]
                            fsteps_straight
                            exact hHold.val 1#64 _ (Or.inl rfl)
                              (fun _ => ⟨hFl3, hWtOk, hSrcFit, hDstFit, QAll,
                                vkab_thaw_eq hRm (fperm% n12)⟩)
                              (fun hNo => absurd hSrcFit (hNo.elim id (fun h => absurd hDstFit h)))
              · intro _Jcm _hJcm; fsteps_straight; fguard => _ _ <;> (fsteps_straight; fjump; rfl)
    · obtain ⟨rfl, rfl⟩ := hOnNoG hGF
      fsteps_straight; fguard => _ _; exact hF5.val m1

#assert_std3 vkab_pack_step_v3_desc_wp

/-! ## 4. Monotonicity Combinators & Function `25`: `brep_vkab_run_analytic_bool_wp` -/

private theorem vkab_esc_mono {xs m Q1 Q2 X1 X2} (h : vkabDetectEscalationSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabDetectEscalationSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h0, brs, vts, R, h1, h2, h3, h4, h5, h6, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h0, brs, vts, R, h1, h2, h3, h4, h5, h6,
      fun rc m' a1 a2 a3 a4 => hQ _ _ (hq rc m' a1 a2 a3 a4)⟩

private theorem vkab_fast_mono {xs m Q1 Q2 X1 X2} (h : vkabFastBuildCellsAndWallsSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabFastBuildCellsAndWallsSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, sA, sB, w, p, sp, cp, pp, bp, sc, op, ns, cc, pc, bc, R,
      a1, a2, a3, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, sA, sB, w, p, sp, cp, pp, bp, sc, op, ns, cc, pc, bc, R, a1, a2, a3,
      fun rc m' d1 d2 => hQ _ _ (hq rc m' d1 d2)⟩

private theorem vkab_cad_mono {xs m Q1 Q2 X1 X2} (h : vkabCadEscalateRegularizeSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabCadEscalateRegularizeSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, sA, sB, bs, w, ad, sh, sp, cp, bp, sc, op, cc, bc, R,
      a1, a2, a3, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, sA, sB, bs, w, ad, sh, sp, cp, bp, sc, op, cc, bc, R, a1, a2, a3,
      fun rc m' d1 d2 d3 => hQ _ _ (hq rc m' d1 d2 d3)⟩

private theorem vkab_pinch_mono {xs m Q1 Q2 X1 X2} (h : vkabDecomposeBranchPinchesSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabDecomposeBranchPinchesSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, f, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, h3, h4, cs, bs, ss, tp, tc, R, a1, a2, a3, a4, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, h3, h4, cs, bs, ss, tp, tc, R, a1, a2, a3, a4,
      fun rc m' d1 d2 => hQ _ _ (hq rc m' d1 d2)⟩

private theorem vkab_star_mono {xs m Q1 Q2 X1 X2} (h : vkabCheckVertexStarsSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabCheckVertexStarsSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, h3, cs, sh, vs, is, nb, a1, a2, a3, a4, a5, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, h3, cs, sh, vs, is, nb, a1, a2, a3, a4, a5,
      fun rc d1 d2 => hQ _ _ (hq rc d1 d2)⟩

private theorem vkab_topo_mono {xs m Q1 Q2 X1 X2} (h : vkabEmitTopoNamesSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabEmitTopoNamesSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, h3, sr, iv, R, a1, a2, a3, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, h3, sr, iv, R, a1, a2, a3,
      fun rc m' d1 d2 d3 => hQ _ _ (hq rc m' d1 d2 d3)⟩

private theorem vkab_pack_mono {xs m Q1 Q2 X1 X2} (h : vkabPackStepV3DescSpec xs m Q1 X1)
    (hQ : ∀ r m', Q1 r m' → Q2 r m') : vkabPackStepV3DescSpec xs m Q2 X2 := by
  rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩
  rcases h with ⟨h0, hq⟩ | ⟨h1, h2, h3, h4, sh, sc, dc, R, a1, a2, a3, a4, hq⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr ⟨h1, h2, h3, h4, sh, sc, dc, R, a1, a2, a3, a4,
      fun rc m' d1 d2 d3 => hQ _ _ (hq rc m' d1 d2 d3)⟩

/-- 25. `brep_vkab_run_analytic_bool_wp` (top-level 1-GPR-arg verified Boolean orchestrator). -/
public theorem vkab_run_analytic_bool_wp (Γ : Env)
    (hEsc : Γ.Has "brep_vkab_detect_escalation" vkabDetectEscalationSpec)
    (hFast : Γ.Has "brep_vkab_fast_build_cells_and_walls" vkabFastBuildCellsAndWallsSpec)
    (hCad : Γ.Has "brep_vkab_cad_escalate_regularize" vkabCadEscalateRegularizeSpec)
    (hPinch : Γ.Has "brep_vkab_decompose_branch_pinches" vkabDecomposeBranchPinchesSpec)
    (hStar : Γ.Has "brep_vkab_check_vertex_stars" vkabCheckVertexStarsSpec)
    (hTopo : Γ.Has "brep_vkab_emit_toponames" vkabEmitTopoNamesSpec)
    (hPack : Γ.Has "brep_vkab_pack_step_v3_desc" vkabPackStepV3DescSpec) :
    ∀ xs m Q X, vkabRunAnalyticBoolSpec xs m Q X →
      Func.wp Γ brep_vkab_run_analytic_bool.body xs m Q X := by
  dsimp [brep_vkab_run_analytic_bool]
  rintro ⟨ctxPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_vkab_run_analytic_bool_body
  rcases hPre with ⟨rfl, hQ⟩ |
    ⟨hCtxNe, op, stepFlags, nSsiBr, nSsiVt, nAtBr, topoCap,
     ssiBrP, ssiVtP, fastInP, fastOutP, cadInP, cadOutP, atBrP, atSecP, pinchOutP, starP,
     linInP, topoOutP, shHdrP, shBufsP, stBufsP, stDescP, escOutP, topoCntP, hHdr0, hBody⟩
  · fsteps_straight; fguard => _ _; exact hQ
  rcases hHdr0 with ⟨hOp64, hSf64, hBr64, hVt64, hAt64, hTc64,
    lOp0, lSf0, lSsiBr0, lNBr0, lSsiVt0, lNVt0, lFastIn0, lFastOut0, lCadIn0, lCadOut0,
    lAtBr0, lNAtBr0, lAtSec0, lPinch0, lStar0, lLin0, lTopo0, lTCap0, lShH0, lShB0,
    lStB0, lStD0, lEsc0, lTCnt0⟩
  rcases hBody with ⟨hBad, hQ⟩ | ⟨hOp2, hEscNe, hTCntNe, hContEsc⟩
  · fsteps_straight; fguard => _ _
    fsteps_straight; apply vkab_wp_load64 lOp0; fsteps_straight; fguard => _ hOpLe; · exact hQ
    fsteps_straight; apply vkab_wp_load64 lEsc0; fsteps_straight; fguard => _ hENe; · exact hQ
    fsteps_straight; apply vkab_wp_load64 lTCnt0; fsteps_straight; fguard => _ hTNe; · exact hQ
    exfalso; rcases hBad with hGt | rfl | rfl
    · rw [vkab_bv64_ofNat_toNat hOp64] at hOpLe; omega
    · exact hENe rfl
    · exact hTNe rfl
  fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOp0; fsteps_straight; fguard => hGt _
  · rw [vkab_bv64_ofNat_toNat hOp64] at hGt; omega
  fsteps_straight; apply vkab_wp_load64 lEsc0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lTCnt0; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lSsiBr0; fsteps_straight; apply vkab_wp_load64 lNBr0
  fsteps_straight; apply vkab_wp_load64 lSsiVt0; fsteps_straight; apply vkab_wp_load64 lNVt0
  fsteps_straight; apply vkab_wp_load64 lEsc0; fsteps_straight
  apply wp_call_of_spec; apply hEsc; refine vkab_esc_mono hContEsc ?_
  rintro ⟨rc0, ⟨⟩⟩ m1 h1
  fsteps_straight; fguard => hNe1 hEq1
  · simp only [hNe1, ↓reduceIte] at h1; exact h1
  simp only [hEq1, ↓reduceIte] at h1
  obtain ⟨esc, lEscVal, hHdr1, hBranch⟩ := h1
  rcases hHdr1 with ⟨_, _, _, _, _, _,
    lOp1, _, _, _, _, _, lFastIn1, lFastOut1, lCadIn1, lCadOut1,
    _, _, _, _, _, _, _, _, _, _, _, _, lEsc1, _⟩
  fsteps_straight; apply vkab_wp_load64 lEsc1; fsteps_straight; apply vkab_wp_load64 lEscVal
  fsteps_straight
  apply wp_join_group (ts := [i64]) (P := fun (_, ()) mT =>
    VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
      ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
      linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q mT)
  · rintro _Jtail ⟨_, ⟨⟩⟩ mT ⟨hHdrT, hTail⟩
    rcases hHdrT with ⟨_, _, _, _, _, _,
      lOpT, lSfT, _, _, _, _, _, _, _, _, _, _, _, _, _,
      lLinT, lTopoT, lTCapT, lShHT, lShBT, lStBT, lStDT, _, lTCntT⟩
    fsteps_straight
    apply wp_join_group (ts := [i64]) (P := fun (_, ()) mP =>
      VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
        ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
        linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP mP ∧
      vkabPackStepV3DescSpec (shHdrP, shBufsP, stBufsP, BitVec.ofNat 64 stepFlags, stDescP, ())
        mP Q (fun _ _ _ _ => False))
    · rintro _Jpk ⟨_, ⟨⟩⟩ mP ⟨hHdrP, hPackPre⟩
      rcases hHdrP with ⟨_, _, _, _, _, _,
        _, lSfP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        lShHP, lShBP, lStBP, lStDP, _, _⟩
      fsteps_straight; apply vkab_wp_load64 lShHP; fsteps_straight; apply vkab_wp_load64 lShBP
      fsteps_straight; apply vkab_wp_load64 lStBP; fsteps_straight; apply vkab_wp_load64 lSfP
      fsteps_straight; apply vkab_wp_load64 lStDP; fsteps_straight
      apply wp_call_of_spec; apply hPack
      exact vkab_pack_mono hPackPre (fun ⟨_, ⟨⟩⟩ _ h => h)
    · intro _Jpk _hJpk
      fsteps_straight; apply vkab_wp_load64 lLinT; fsteps_straight; fguard => hLinNe hLinEq
      · simp only [hLinNe, ↓reduceIte] at hTail
        fsteps_straight; apply vkab_wp_load64 lLinT; fsteps_straight; apply vkab_wp_load64 lOpT
        fsteps_straight; apply vkab_wp_load64 lTopoT; fsteps_straight; apply vkab_wp_load64 lTCapT
        fsteps_straight; apply vkab_wp_load64 lTCntT; fsteps_straight
        apply wp_call_of_spec; apply hTopo; refine vkab_topo_mono hTail ?_
        rintro ⟨rcT, ⟨⟩⟩ m2 h2
        fsteps_straight; fguard => hNeT hEqT
        · simp only [hNeT, ↓reduceIte] at h2; exact h2
        · simp only [hEqT, ↓reduceIte] at h2; fsteps_straight; fjump; exact h2
      · have hTail0 : ∃ R : Mem 64 → Prop, (VkabWord64Slots topoCntP 1 ⋆ R) mT ∧
            ∀ m1, (cell64 topoCntP 0#64 ⋆ R) m1 →
              VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP m1 ∧
              vkabPackStepV3DescSpec
                (shHdrP, shBufsP, stBufsP, BitVec.ofNat 64 stepFlags, stDescP, ())
                m1 Q (fun _ _ _ _ => False) := by
          split at hTail
          · exact hTail
          · exact absurd hLinEq (by assumption)
        obtain ⟨RT, hSlotT, hPostT⟩ := hTail0
        obtain ⟨st0, hM0⟩ := vkab_word64Slots_one_store 0#64 hSlotT
        fsteps_straight; apply vkab_wp_load64 lTCntT; fsteps_straight
        apply vkab_wp_store64_arg st0; dsimp only [Arg.val]; fsteps_straight; fjump
        exact hPostT _ hM0
  · intro _Jtail _hJtail; fsteps_straight; fguard => hEsc0 hEscNe0
    · simp only [hEsc0, ↓reduceIte] at hBranch
      let fastCont :=
        vkabFastBuildCellsAndWallsSpec (fastInP, fastOutP, ()) m1
          (fun (rcF, ()) m2 =>
            if rcF = BitVec.ofNat 64 vkabOk then
              VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m2
            else Q (rcF, ()) m2)
          (fun _ _ _ _ => False)
      apply wp_join_group (ts := []) (P := fun () mx => m1 = mx ∧ fastCont)
      · rintro _Jfop ⟨⟩ _ ⟨rfl, hFastPre⟩
        fsteps_straight; apply vkab_wp_load64 lFastIn1
        fsteps_straight; apply vkab_wp_load64 lFastOut1
        fsteps_straight; apply wp_call_of_spec; apply hFast; refine vkab_fast_mono hFastPre ?_
        rintro ⟨rcF, ⟨⟩⟩ m2 h2; fsteps_straight; fguard => hNeF hEqF
        · simp only [hNeF, ↓reduceIte] at h2; exact h2
        · simp only [hEqF, ↓reduceIte] at h2; fsteps_straight; fjump; exact h2
      · intro _Jfop _hJfop
        fsteps_straight; apply vkab_wp_load64 lFastIn1; fsteps_straight; fguard => hFiNe hFiEq
        · simp only [hFiNe, ↓reduceIte] at hBranch
          obtain ⟨fOp, lfOp, hFopBr⟩ := hBranch
          fsteps_straight; apply vkab_wp_load64 lFastIn1
          fsteps_straight; apply vkab_wp_load64 lfOp
          fsteps_straight; apply vkab_wp_load64 lOp1
          fsteps_straight; fguard => hOpNe hOpEq
          · split at hFopBr
            · exact hFopBr
            · exact absurd hOpNe (by assumption)
          · split at hFopBr
            · exact absurd hOpEq (by assumption)
            · fsteps_straight; fjump; exact ⟨rfl, hFopBr⟩
        · have hBranch' : fastCont := by
            split at hBranch
            · exact hBranch
            · exact absurd hFiEq (by assumption)
          fsteps_straight; fjump; exact ⟨rfl, hBranch'⟩
    · simp only [hEscNe0, ↓reduceIte] at hBranch
      let cadCont :=
        vkabCadEscalateRegularizeSpec (cadInP, cadOutP, ()) m1
          (fun (rcC, ()) m2 =>
            if rcC = BitVec.ofNat 64 vkabOk then
              ∃ c3P nCells shP nSh : BitVec 64,
                loadVal m2 i64 cadOutP = some c3P ∧
                loadVal m2 i64 (cadInP + 40#64) = some nCells ∧
                loadVal m2 i64 (cadInP + 64#64) = some shP ∧
                loadVal m2 i64 (cadInP + 72#64) = some nSh ∧
                VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                  ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP
                  starP linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP
                  m2 ∧
                let afterPinch (m3 : Mem 64) : Prop :=
                  loadVal m3 i64 cadOutP = some c3P ∧
                  loadVal m3 i64 (cadInP + 40#64) = some nCells ∧
                  loadVal m3 i64 (cadInP + 64#64) = some shP ∧
                  loadVal m3 i64 (cadInP + 72#64) = some nSh ∧
                  VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                    ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP
                    starP linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP
                    m3 ∧
                  if starP ≠ 0#64 ∧ nSh ≠ 0#64 then
                    vkabCheckVertexStarsSpec (c3P, nCells, shP, nSh, starP, ()) m3
                      (fun (rcS, ()) m4 =>
                        if rcS = BitVec.ofNat 64 vkabOk then
                          VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr
                            topoCap ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP
                            atSecP pinchOutP starP linInP topoOutP shHdrP shBufsP stBufsP
                            stDescP escOutP topoCntP Q m4
                        else Q (rcS, ()) m4)
                      (fun _ _ _ _ => False)
                  else
                    VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                      ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP
                      starP linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP
                      topoCntP Q m3
                if nAtBr = 0 then afterPinch m2
                else
                  vkabDecomposeBranchPinchesSpec
                    (c3P, nCells, atBrP, BitVec.ofNat 64 nAtBr, atSecP, pinchOutP, ()) m2
                    (fun (rcP, ()) m3 =>
                      if rcP = BitVec.ofNat 64 vkabOk then afterPinch m3
                      else Q (rcP, ()) m3)
                    (fun _ _ _ _ => False)
            else Q (rcC, ()) m2)
          (fun _ _ _ _ => False)
      apply wp_join_group (ts := []) (P := fun () mx => m1 = mx ∧ cadCont)
      · rintro _Jcop ⟨⟩ _ ⟨rfl, hCadPre⟩
        fsteps_straight; apply vkab_wp_load64 lCadIn1
        fsteps_straight; apply vkab_wp_load64 lCadOut1
        fsteps_straight; apply wp_call_of_spec; apply hCad; refine vkab_cad_mono hCadPre ?_
        rintro ⟨rcC, ⟨⟩⟩ m2 h2; fsteps_straight; fguard => hNeC hEqC
        · simp only [hNeC, ↓reduceIte] at h2; exact h2
        simp only [hEqC, ↓reduceIte] at h2
        obtain ⟨c3P, nCells, shP, nSh, lc3_2, lnc_2, lsh_2, lnsh_2, hHdr2, hPinchCont⟩ := h2
        let afterPinch (m3 : Mem 64) : Prop :=
          loadVal m3 i64 cadOutP = some c3P ∧ loadVal m3 i64 (cadInP + 40#64) = some nCells ∧
          loadVal m3 i64 (cadInP + 64#64) = some shP ∧ loadVal m3 i64 (cadInP + 72#64) = some nSh ∧
          VkabPipelineCtxHdrAt ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
            ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
            linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP m3 ∧
          if starP ≠ 0#64 ∧ nSh ≠ 0#64 then
            vkabCheckVertexStarsSpec (c3P, nCells, shP, nSh, starP, ()) m3
              (fun (rcS, ()) m4 =>
                if rcS = 1#64 then
                  VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                    ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                    linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m4
                else Q (rcS, ()) m4) (fun _ _ _ _ => False)
          else
            VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
              ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
              linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m3
        apply wp_join_group (ts := [i64]) (P := fun (_, ()) m3 => afterPinch m3)
        · rintro _Jap ⟨_, ⟨⟩⟩ m3 ⟨lc3_3, lnc_3, lsh_3, lnsh_3, hHdr3, hStarCont⟩
          rcases hHdr3 with ⟨_, _, _, _, _, _,
            _, _, _, _, _, _, _, _, lCadIn3, lCadOut3, _, _, _, _, lStar3,
            _, _, _, _, _, _, _, _, _⟩
          fsteps_straight
          apply wp_join_group (ts := [i64]) (P := fun (_, ()) mT =>
            VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
              ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
              linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q mT)
          · rintro _Jst ⟨_, ⟨⟩⟩ mT hT; fsteps_straight; fjump; exact hT
          · intro _Jst _hJst
            fsteps_straight; apply vkab_wp_load64 lStar3; fsteps_straight; fguard => hStNe hSt0
            · fsteps_straight; apply vkab_wp_load64 lCadIn3
              fsteps_straight; apply vkab_wp_load64 lnsh_3
              fsteps_straight; fguard => hShPos hSh0
              · have hShNe0 : nSh ≠ 0#64 := fun h => by rw [h] at hShPos; simp at hShPos
                have hStar' : vkabCheckVertexStarsSpec (c3P, nCells, shP, nSh, starP, ()) m3
                    (fun (rcS, ()) m4 =>
                      if rcS = 1#64 then
                        VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                          ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                          linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m4
                      else Q (rcS, ()) m4) (fun _ _ _ _ => False) := by
                  split at hStarCont
                  · exact hStarCont
                  · exact absurd (And.intro hStNe hShNe0) (by assumption)
                fsteps_straight; apply vkab_wp_load64 lCadOut3
                fsteps_straight; apply vkab_wp_load64 lc3_3
                fsteps_straight; apply vkab_wp_load64 lCadIn3
                fsteps_straight; apply vkab_wp_load64 lnc_3
                fsteps_straight; apply vkab_wp_load64 lCadIn3
                fsteps_straight; apply vkab_wp_load64 lsh_3
                fsteps_straight; apply vkab_wp_load64 lCadIn3
                fsteps_straight; apply vkab_wp_load64 lnsh_3
                fsteps_straight; apply vkab_wp_load64 lStar3; fsteps_straight
                apply wp_call_of_spec; apply hStar; refine vkab_star_mono hStar' ?_
                rintro ⟨rcS, ⟨⟩⟩ m4 h4; fsteps_straight; fguard => hNeS hEqS
                · simp only [hNeS, ↓reduceIte] at h4; exact h4
                · simp only [hEqS, ↓reduceIte] at h4; fsteps_straight; fjump; exact h4
              · have hShEq0 : nSh = 0#64 := BitVec.eq_of_toNat_eq (by
                  have : (0#64 : BitVec 64).toNat = 0 := rfl; omega)
                have hTail' : VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                    ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                    linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m3 := by
                  split at hStarCont
                  · rename_i hC; exact absurd hShEq0 hC.2
                  · exact hStarCont
                fsteps_straight; fjump; exact hTail'
            · have hTail' : VkabPipelineTailCont ctxPtr op stepFlags nSsiBr nSsiVt nAtBr topoCap
                  ssiBrP ssiVtP fastInP fastOutP cadInP cadOutP atBrP atSecP pinchOutP starP
                  linInP topoOutP shHdrP shBufsP stBufsP stDescP escOutP topoCntP Q m3 := by
                split at hStarCont
                · rename_i hC; exact absurd hSt0 hC.1
                · exact hStarCont
              fsteps_straight; fjump; exact hTail'
        · intro _Jap _hJap
          rcases hHdr2 with ⟨_, _, _, _, _, _,
            _, _, _, _, _, _, _, _, lCadIn2, lCadOut2, lAtBr2, lNAtBr2, lAtSec2, lPinch2,
            _, _, _, _, _, _, _, _, _, _⟩
          fsteps_straight; apply vkab_wp_load64 lNAtBr2; fsteps_straight; fguard => hAtPos hAt0
          · have hNe0 : nAtBr ≠ 0 := fun h => by
              rw [vkab_bv64_ofNat_toNat hAt64] at hAtPos; omega
            simp only [hNe0, ↓reduceIte] at hPinchCont
            fsteps_straight; apply vkab_wp_load64 lCadOut2
            fsteps_straight; apply vkab_wp_load64 lc3_2
            fsteps_straight; apply vkab_wp_load64 lCadIn2
            fsteps_straight; apply vkab_wp_load64 lnc_2
            fsteps_straight; apply vkab_wp_load64 lAtBr2
            fsteps_straight; apply vkab_wp_load64 lNAtBr2
            fsteps_straight; apply vkab_wp_load64 lAtSec2
            fsteps_straight; apply vkab_wp_load64 lPinch2
            fsteps_straight; apply wp_call_of_spec; apply hPinch
            refine vkab_pinch_mono hPinchCont ?_
            rintro ⟨rcP, ⟨⟩⟩ m3 h3; fsteps_straight; fguard => hNeP hEqP
            · simp only [hNeP, ↓reduceIte] at h3; exact h3
            · simp only [hEqP, ↓reduceIte] at h3; fsteps_straight; fjump; exact h3
          · have hEq0 : nAtBr = 0 := by
              rw [vkab_bv64_ofNat_toNat hAt64] at hAt0; omega
            have hPinch' : afterPinch m2 := by
              split at hPinchCont
              · exact hPinchCont
              · exact absurd hEq0 (by assumption)
            fsteps_straight; fjump; exact hPinch'
      · intro _Jcop _hJcop
        fsteps_straight; apply vkab_wp_load64 lCadIn1; fsteps_straight; fguard => hCiNe hCiEq
        · simp only [hCiNe, ↓reduceIte] at hBranch
          obtain ⟨cOp, lcOp, hCopBr⟩ := hBranch
          fsteps_straight; apply vkab_wp_load64 lCadIn1
          fsteps_straight; apply vkab_wp_load64 lcOp
          fsteps_straight; apply vkab_wp_load64 lOp1
          fsteps_straight; fguard => hOpNe hOpEq
          · split at hCopBr
            · exact hCopBr
            · exact absurd hOpNe (by assumption)
          · split at hCopBr
            · exact absurd hOpEq (by assumption)
            · fsteps_straight; fjump; exact ⟨rfl, hCopBr⟩
        · have hBranch' : cadCont := by
            split at hBranch
            · exact hBranch
            · exact absurd hCiEq (by assumption)
          fsteps_straight; fjump; exact ⟨rfl, hBranch'⟩

#assert_std3 vkab_run_analytic_bool_wp

end LeanQbe.T.Examples.BRep.Proofs
