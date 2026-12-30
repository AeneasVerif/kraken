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
# FrameCalc V2.10 StepV3 Geometry Packer WP Proof (`24`)
  (`BRep/Proofs/VKernelAnalyticBoolPackGeomWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) Tier-1 WP proof for:
24. `vkab_pack_step_v3_geom_wp` — exact `VkabStepV3PackedGeomAt sbPtr sh R m'` matching
    `vkabPackStepV3Verts`, `sh.ctrlPts`, `sh.knots`, `sh.pcurvePts`, `sh.pcurves`, and
    `vkabPackStepV3Edges`.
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

/-! ## 1. Shared Array-Store & Framing Helpers (`public`, reused by `PackWp`) -/

public theorem vkab_array64_store {base : BitVec 64} {ws : List (BitVec 64)}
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

public theorem vkab_loopsOk_max_bounds {sh : VkabShellModel} (h : VkabShellLoopsOk sh) :
    sh.hdr.nVerts ≤ 16384 ∧ sh.hdr.nCtrlPts ≤ 16384 ∧ sh.hdr.nKnots ≤ 16384 ∧
    sh.hdr.nPcurvePts ≤ 16384 ∧ sh.hdr.nPcurves ≤ 16384 ∧ sh.hdr.nEdges ≤ 16384 ∧
    sh.hdr.nHes ≤ 16384 ∧ sh.hdr.nLoops ≤ 16384 ∧ sh.hdr.nFaces ≤ 16384 ∧
    sh.hdr.nShells ≤ 16384 ∧ sh.hdr.nSolids ≤ 16384 ∧
    (∀ (fi : Nat) (hfi : fi < sh.faces.length), (sh.faces[fi]'hfi).surfId < sh.hdr.nSurfs) := by
  rcases h with ⟨_, a1, _, _, _, _, a2, _, a3, _, a4, _, a5, _, _, a6, _, _, a7, _, _,
    _, a8, _, _, a9, _, _, a10, _, _, a11, _, _, _, _, _, _, _, _, _, hFcs, _⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, fun fi hfi => (hFcs fi hfi).2.1⟩

public theorem vkab_frame_hdr_bufs {P R : Mem 64 → Prop} {hdrPtr bufsPtr : BitVec 64}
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

public theorem vkab_pcurveSlot_write_exact {p : BitVec 64}
    (v0 v1 v2 v3 v4 v5 : BitVec 32) (v6 : BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepPcurveSlot p ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i32 p v0; let m2 := storeMem m1 i32 (p + 4#64) v1
    let m3 := storeMem m2 i32 (p + 8#64) v2; let m4 := storeMem m3 i32 (p + 12#64) v3
    let m5 := storeMem m4 i32 (p + 16#64) v4; let m6 := storeMem m5 i32 (p + 20#64) v5
    let m7 := storeMem m6 i64 (p + 24#64) v6
    storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
    storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
    storeOk m6 i64 (p + 24#64) ∧
    (∃ Q1, (Q1 ⋆ Eq mR) m1) ∧ (∃ Q2, (Q2 ⋆ Eq mR) m2) ∧ (∃ Q3, (Q3 ⋆ Eq mR) m3) ∧
    (∃ Q4, (Q4 ⋆ Eq mR) m4) ∧ (∃ Q5, (Q5 ⋆ Eq mR) m5) ∧ (∃ Q6, (Q6 ⋆ Eq mR) m6) ∧
    ((array (t := i32) p [v0, v1, v2, v3, v4, v5] ⋆ cell64 (p + 24#64) v6) ⋆ (P ⋆ Eq mR)) m7 := by
  obtain ⟨mS, mRest, hu, hdj, ⟨w32, w64, hw6, hSlot⟩, hRest⟩ := sep_iff.mp hm
  have hm0 : (array (t := i32) p w32 ⋆ (cell64 (p + 24#64) w64 ⋆ (P ⋆ Eq mR))) m := by
    have h1 := sep_iff.mpr ⟨mS, mRest, hu, hdj, hSlot, hRest⟩; fperm h1
  obtain ⟨s0, h1⟩ := vkab_array32_store (i := 0) (by omega) v0 hm0
  rw [show p + BitVec.ofNat 64 (4 * 0) = p by simp] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_array32_store (i := 1) (by rw [List.length_set]; omega) v1 h1
  obtain ⟨s2, h3⟩ := vkab_array32_store (i := 2) (by simp [hw6]) v2 h2
  obtain ⟨s3, h4⟩ := vkab_array32_store (i := 3) (by simp [hw6]) v3 h3
  obtain ⟨s4, h5⟩ := vkab_array32_store (i := 4) (by simp [hw6]) v4 h4
  obtain ⟨s5, h6⟩ := vkab_array32_store (i := 5) (by simp [hw6]) v5 h5
  obtain ⟨s6, h7⟩ := store_cell64 v6 (fperm% h6 : (cell64 (p + 24#64) w64 ⋆ _) _)
  have hwEq : ((((((w32.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5) =
      [v0, v1, v2, v3, v4, v5] := by
    rcases w32 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩
      <;> simp at hw6; rfl
  rw [hwEq] at h7
  exact ⟨s0, s1, s2, s3, s4, s5, s6,
    ⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, ⟨_, by fperm h3⟩,
    ⟨_, by fperm h4⟩, ⟨_, by fperm h5⟩, ⟨_, by fperm h6⟩, by fperm h7⟩

/-! ## 2. Prefix-Advancing Array Helpers (`Vert`, `CtrlPt`, `Knot`, `Pt2`, `Pcurve`, `Edge`) -/

private theorem vkab_w64_pop2 {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (v0 v1 : BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabWord64Slots p (2 * n) ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    (∃ Q1, (Q1 ⋆ Eq mR) m1) ∧
    (array64 p [v0, v1] ⋆ VkabWord64Slots (p + 16#64) (2 * (n - 1)) ⋆ (P ⋆ Eq mR)) m2 := by
  have heq : 2 * n = 2 + 2 * (n - 1) := by omega
  rw [heq, vkab_word64Slots_append] at hm
  simp only [VkabWord64Slots] at hm
  obtain ⟨s0, h1⟩ := vkab_word64Slots_one_store v0
    (by simp only [VkabWord64Slots]; fperm hm : (VkabWord64Slots p 1 ⋆ _) m)
  obtain ⟨s1, h2⟩ := vkab_word64Slots_one_store v1
    (by simp only [VkabWord64Slots]; fperm h1 : (VkabWord64Slots (p + 8#64) 1 ⋆ _) _)
  have ha16 : p + BitVec.ofNat 64 (8 * 2) = p + 16#64 := rfl
  rw [ha16] at h2
  have ha2 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨s0, s1, ⟨_, by fperm h1⟩, ?_⟩
  simp only [array64]; fperm h2

private theorem vkab_w64_pop4 {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (v0 v1 v2 v3 : BitVec 64) {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabWord64Slots p (4 * n) ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2
    let m4 := storeMem m3 i64 (p + 24#64) v3
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (∃ Q1, (Q1 ⋆ Eq mR) m1) ∧ (∃ Q2, (Q2 ⋆ Eq mR) m2) ∧ (∃ Q3, (Q3 ⋆ Eq mR) m3) ∧
    (array64 p [v0, v1, v2, v3] ⋆ VkabWord64Slots (p + 32#64) (4 * (n - 1)) ⋆ (P ⋆ Eq mR)) m4 := by
  have heq : 4 * n = 4 + 4 * (n - 1) := by omega
  rw [heq, vkab_word64Slots_append] at hm
  simp only [VkabWord64Slots] at hm
  have ha16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha24 : p + 16#64 + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha16' : p + 8 + 8 = p + 16#64 := ha16
  have ha24' : p + 16#64 + 8 = p + 24#64 := ha24
  have ha32 : p + BitVec.ofNat 64 (8 * 4) = p + 32#64 := rfl
  rw [ha16, ha24, ha32] at hm
  obtain ⟨s0, h1⟩ := vkab_word64Slots_one_store v0
    (by simp only [VkabWord64Slots]; fperm hm : (VkabWord64Slots p 1 ⋆ _) m)
  obtain ⟨s1, h2⟩ := vkab_word64Slots_one_store v1
    (by simp only [VkabWord64Slots]; fperm h1 : (VkabWord64Slots (p + 8#64) 1 ⋆ _) _)
  obtain ⟨s2, h3⟩ := vkab_word64Slots_one_store v2
    (by simp only [VkabWord64Slots]; fperm h2 : (VkabWord64Slots (p + 16#64) 1 ⋆ _) _)
  obtain ⟨s3, h4⟩ := vkab_word64Slots_one_store v3
    (by simp only [VkabWord64Slots]; fperm h3 : (VkabWord64Slots (p + 24#64) 1 ⋆ _) _)
  refine ⟨s0, s1, s2, s3, ⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, ⟨_, by fperm h3⟩, ?_⟩
  simp only [array64]; rw [ha16', ha24']; fperm h4

private theorem vkab_stepVertArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepVertModel) :
    VkabStepVertArrayAt base (xs ++ ys) =
      (VkabStepVertArrayAt base xs ⋆
       VkabStepVertArrayAt (base + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkabStepVertArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepVertArrayAt]; rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        base + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_stepCtrlPtArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepCtrlPtModel) :
    VkabStepCtrlPtArrayAt base (xs ++ ys) =
      (VkabStepCtrlPtArrayAt base xs ⋆
       VkabStepCtrlPtArrayAt (base + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabStepCtrlPtArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepCtrlPtArrayAt]; rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        base + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_stepKnotArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepKnotModel) :
    VkabStepKnotArrayAt base (xs ++ ys) =
      (VkabStepKnotArrayAt base xs ⋆
       VkabStepKnotArrayAt (base + BitVec.ofNat 64 (16 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkabStepKnotArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepKnotArrayAt]; rw [ih (base + 16#64)]
    have hptr : base + 16#64 + BitVec.ofNat 64 (16 * rest.length) =
        base + BitVec.ofNat 64 (16 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_stepPt2ArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepPt2Model) :
    VkabStepPt2ArrayAt base (xs ++ ys) =
      (VkabStepPt2ArrayAt base xs ⋆
       VkabStepPt2ArrayAt (base + BitVec.ofNat 64 (16 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkabStepPt2ArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepPt2ArrayAt]; rw [ih (base + 16#64)]
    have hptr : base + 16#64 + BitVec.ofNat 64 (16 * rest.length) =
        base + BitVec.ofNat 64 (16 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_stepPcurveArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepPcurveModel) :
    VkabStepPcurveArrayAt base (xs ++ ys) =
      (VkabStepPcurveArrayAt base xs ⋆
       VkabStepPcurveArrayAt (base + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabStepPcurveArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepPcurveArrayAt]; rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        base + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_stepEdgeArrayAt_append (base : BitVec 64)
    (xs ys : List VkabStepEdgeModel) :
    VkabStepEdgeArrayAt base (xs ++ ys) =
      (VkabStepEdgeArrayAt base xs ⋆
       VkabStepEdgeArrayAt (base + BitVec.ofNat 64 (144 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, VkabStepEdgeArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabStepEdgeArrayAt]; rw [ih (base + 144#64)]
    have hptr : base + 144#64 + BitVec.ofNat 64 (144 * rest.length) =
        base + BitVec.ofNat 64 (144 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_pack_vert_step {dvp i : BitVec 64} {sh : VkabShellModel} {n : Nat}
    (hLen : sh.verts.length = n) (hi : i.toNat < n)
    (hx : vkabInI64 (sh.verts[i.toNat]'(by omega)).pt.xS)
    (hy : vkabInI64 (sh.verts[i.toNat]'(by omega)).pt.yS)
    (hz : vkabInI64 (sh.verts[i.toNat]'(by omega)).pt.zS)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepVertArrayAt dvp ((vkabPackStepV3Verts sh).take i.toNat) ⋆
           VkabWord64Slots (dvp + BitVec.ofNat 64 (32 * i.toNat)) (4 * (n - i.toNat)) ⋆
           (P ⋆ Eq mR)) m) :
    let v := sh.verts[i.toNat]'(by omega)
    let p := dvp + i * 32#64
    let m1 := storeMem m i64 p i
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 v.pt.xS)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 v.pt.yS)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 v.pt.zS)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (∃ Q1, (Q1 ⋆ Eq mR) m1) ∧ (∃ Q2, (Q2 ⋆ Eq mR) m2) ∧ (∃ Q3, (Q3 ⋆ Eq mR) m3) ∧
    (VkabStepVertArrayAt dvp ((vkabPackStepV3Verts sh).take (i.toNat + 1)) ⋆
     VkabWord64Slots (dvp + BitVec.ofNat 64 (32 * (i.toNat + 1))) (4 * (n - (i.toNat + 1))) ⋆
     (P ⋆ Eq mR)) m4 := by
  have hOff := vkab_bv64_mul_off dvp i 32
  let v := sh.verts[i.toNat]'(by omega)
  obtain ⟨s0, s1, s2, s3, h1, h2, h3, h4⟩ := vkab_w64_pop4 (n := n - i.toNat) (by omega) i
    (BitVec.ofInt 64 v.pt.xS) (BitVec.ofInt 64 v.pt.yS) (BitVec.ofInt 64 v.pt.zS)
    (P := VkabStepVertArrayAt dvp ((vkabPackStepV3Verts sh).take i.toNat) ⋆ P)
    (by fperm hm)
  rw [← hOff] at s0 s1 s2 s3 h1 h2 h3
  have hPLen : (vkabPackStepV3Verts sh).length = n := by simp [vkabPackStepV3Verts, hLen]
  have hElem : (vkabPackStepV3Verts sh)[i.toNat]'(by omega) = { v with geomVertId := i.toNat } := by
    simp only [vkabPackStepV3Verts, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hSub : n - i.toNat - 1 = n - (i.toNat + 1) := by omega
  have hNextOff : dvp + BitVec.ofNat 64 (32 * i.toNat) + 32#64 =
      dvp + BitVec.ofNat 64 (32 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨s0, s1, s2, s3, h1, h2, h3, ?_⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepVertArrayAt_append,
      List.length_take_of_le (by omega), hElem]
  simp only [VkabStepVertArrayAt]
  rw [hSub, hNextOff] at h4
  have hAt : ∀ mx, array64 (dvp + BitVec.ofNat 64 (32 * i.toNat))
      [i, BitVec.ofInt 64 v.pt.xS, BitVec.ofInt 64 v.pt.yS, BitVec.ofInt 64 v.pt.zS] mx →
      VkabStepVertAt (dvp + BitVec.ofNat 64 (32 * i.toNat)) { v with geomVertId := i.toNat } mx :=
    fun mx hmx => ⟨i.isLt, hx, hy, hz, by rwa [BitVec.ofNat_toNat]⟩
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% h4 : (array64 (dvp + BitVec.ofNat 64 (32 * i.toNat)) _ ⋆ _) _)
  have hC : (VkabStepVertAt (dvp + BitVec.ofNat 64 (32 * i.toNat))
      { v with geomVertId := i.toNat } ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, hAt ma hma, hmb⟩
  rw [hOff]; fperm hC

private theorem vkab_pack_ctrl_step {dcp i : BitVec 64} {cs : List VkabStepCtrlPtModel} {n : Nat}
    (hLen : cs.length = n) (hi : i.toNat < n)
    (hx : vkabInI64 (cs[i.toNat]'(by omega)).pt.xS)
    (hy : vkabInI64 (cs[i.toNat]'(by omega)).pt.yS)
    (hz : vkabInI64 (cs[i.toNat]'(by omega)).pt.zS)
    (hw : (cs[i.toNat]'(by omega)).wS < 2 ^ 64)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepCtrlPtArrayAt dcp (cs.take i.toNat) ⋆
           VkabWord64Slots (dcp + BitVec.ofNat 64 (32 * i.toNat)) (4 * (n - i.toNat)) ⋆
           (P ⋆ Eq mR)) m) :
    let c := cs[i.toNat]'(by omega)
    let p := dcp + i * 32#64
    let m1 := storeMem m i64 p (BitVec.ofInt 64 c.pt.xS)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 c.pt.yS)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 c.pt.zS)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 c.wS)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (∃ Q1, (Q1 ⋆ Eq mR) m1) ∧ (∃ Q2, (Q2 ⋆ Eq mR) m2) ∧ (∃ Q3, (Q3 ⋆ Eq mR) m3) ∧
    (VkabStepCtrlPtArrayAt dcp (cs.take (i.toNat + 1)) ⋆
     VkabWord64Slots (dcp + BitVec.ofNat 64 (32 * (i.toNat + 1))) (4 * (n - (i.toNat + 1))) ⋆
     (P ⋆ Eq mR)) m4 := by
  have hOff := vkab_bv64_mul_off dcp i 32
  let c := cs[i.toNat]'(by omega)
  obtain ⟨s0, s1, s2, s3, h1, h2, h3, h4⟩ := vkab_w64_pop4 (n := n - i.toNat) (by omega)
    (BitVec.ofInt 64 c.pt.xS) (BitVec.ofInt 64 c.pt.yS) (BitVec.ofInt 64 c.pt.zS)
    (BitVec.ofNat 64 c.wS) (P := VkabStepCtrlPtArrayAt dcp (cs.take i.toNat) ⋆ P) (by fperm hm)
  rw [← hOff] at s0 s1 s2 s3 h1 h2 h3
  have hSub : n - i.toNat - 1 = n - (i.toNat + 1) := by omega
  have hNextOff : dcp + BitVec.ofNat 64 (32 * i.toNat) + 32#64 =
      dcp + BitVec.ofNat 64 (32 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨s0, s1, s2, s3, h1, h2, h3, ?_⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepCtrlPtArrayAt_append,
      List.length_take_of_le (by omega)]
  simp only [VkabStepCtrlPtArrayAt]
  rw [hSub, hNextOff] at h4
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% h4 : (array64 (dcp + BitVec.ofNat 64 (32 * i.toNat)) _ ⋆ _) _)
  have hC : (VkabStepCtrlPtAt (dcp + BitVec.ofNat 64 (32 * i.toNat)) c ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨hx, hy, hz, hw, hma⟩, hmb⟩
  rw [hOff]; fperm hC

private theorem vkab_pack_knot_step {dkp i : BitVec 64} {ks : List VkabStepKnotModel} {n : Nat}
    (hLen : ks.length = n) (hi : i.toNat < n)
    (hu : vkabInI64 (ks[i.toNat]'(by omega)).uS) (hmul : (ks[i.toNat]'(by omega)).mult < 2 ^ 64)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepKnotArrayAt dkp (ks.take i.toNat) ⋆
           VkabWord64Slots (dkp + BitVec.ofNat 64 (16 * i.toNat)) (2 * (n - i.toNat)) ⋆
           (P ⋆ Eq mR)) m) :
    let k := ks[i.toNat]'(by omega)
    let p := dkp + i * 16#64
    let m1 := storeMem m i64 p (BitVec.ofInt 64 k.uS)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 k.mult)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ (∃ Q1, (Q1 ⋆ Eq mR) m1) ∧
    (VkabStepKnotArrayAt dkp (ks.take (i.toNat + 1)) ⋆
     VkabWord64Slots (dkp + BitVec.ofNat 64 (16 * (i.toNat + 1))) (2 * (n - (i.toNat + 1))) ⋆
     (P ⋆ Eq mR)) m2 := by
  have hOff := vkab_bv64_mul_off dkp i 16
  let k := ks[i.toNat]'(by omega)
  obtain ⟨s0, s1, h1, h2⟩ := vkab_w64_pop2 (n := n - i.toNat) (by omega)
    (BitVec.ofInt 64 k.uS) (BitVec.ofNat 64 k.mult)
    (P := VkabStepKnotArrayAt dkp (ks.take i.toNat) ⋆ P) (by fperm hm)
  rw [← hOff] at s0 s1 h1
  have hSub : n - i.toNat - 1 = n - (i.toNat + 1) := by omega
  have hNextOff : dkp + BitVec.ofNat 64 (16 * i.toNat) + 16#64 =
      dkp + BitVec.ofNat 64 (16 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨s0, s1, h1, ?_⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepKnotArrayAt_append,
      List.length_take_of_le (by omega)]
  simp only [VkabStepKnotArrayAt]
  rw [hSub, hNextOff] at h2
  obtain ⟨ma, mb, hu', hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% h2 : (array64 (dkp + BitVec.ofNat 64 (16 * i.toNat)) _ ⋆ _) _)
  have hC : (VkabStepKnotAt (dkp + BitVec.ofNat 64 (16 * i.toNat)) k ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu', hdj, ⟨hu, hmul, hma⟩, hmb⟩
  rw [hOff]; fperm hC

private theorem vkab_pack_pt2_step {dp2p i : BitVec 64} {qs : List VkabStepPt2Model} {n : Nat}
    (hLen : qs.length = n) (hi : i.toNat < n)
    (hu : vkabInI64 (qs[i.toNat]'(by omega)).uS) (hv : vkabInI64 (qs[i.toNat]'(by omega)).vS)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepPt2ArrayAt dp2p (qs.take i.toNat) ⋆
           VkabWord64Slots (dp2p + BitVec.ofNat 64 (16 * i.toNat)) (2 * (n - i.toNat)) ⋆
           (P ⋆ Eq mR)) m) :
    let q := qs[i.toNat]'(by omega)
    let p := dp2p + i * 16#64
    let m1 := storeMem m i64 p (BitVec.ofInt 64 q.uS)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 q.vS)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ (∃ Q1, (Q1 ⋆ Eq mR) m1) ∧
    (VkabStepPt2ArrayAt dp2p (qs.take (i.toNat + 1)) ⋆
     VkabWord64Slots (dp2p + BitVec.ofNat 64 (16 * (i.toNat + 1))) (2 * (n - (i.toNat + 1))) ⋆
     (P ⋆ Eq mR)) m2 := by
  have hOff := vkab_bv64_mul_off dp2p i 16
  let q := qs[i.toNat]'(by omega)
  obtain ⟨s0, s1, h1, h2⟩ := vkab_w64_pop2 (n := n - i.toNat) (by omega)
    (BitVec.ofInt 64 q.uS) (BitVec.ofInt 64 q.vS)
    (P := VkabStepPt2ArrayAt dp2p (qs.take i.toNat) ⋆ P) (by fperm hm)
  rw [← hOff] at s0 s1 h1
  have hSub : n - i.toNat - 1 = n - (i.toNat + 1) := by omega
  have hNextOff : dp2p + BitVec.ofNat 64 (16 * i.toNat) + 16#64 =
      dp2p + BitVec.ofNat 64 (16 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨s0, s1, h1, ?_⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepPt2ArrayAt_append,
      List.length_take_of_le (by omega)]
  simp only [VkabStepPt2ArrayAt]
  rw [hSub, hNextOff] at h2
  obtain ⟨ma, mb, hu', hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% h2 : (array64 (dp2p + BitVec.ofNat 64 (16 * i.toNat)) _ ⋆ _) _)
  have hC : (VkabStepPt2At (dp2p + BitVec.ofNat 64 (16 * i.toNat)) q ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu', hdj, ⟨hu, hv, hma⟩, hmb⟩
  rw [hOff]; fperm hC

private theorem vkab_pack_pcurve_step {dpcp i : BitVec 64} {pcs : List VkabStepPcurveModel}
    {n : Nat}
    (hLen : pcs.length = n) (hi : i.toNat < n)
    (h0 : (pcs[i.toNat]'(by omega)).faceId < 2 ^ 32)
    (h1 : (pcs[i.toNat]'(by omega)).deg < 2 ^ 32)
    (h2 : (pcs[i.toNat]'(by omega)).ptStart < 2 ^ 32)
    (h3 : (pcs[i.toNat]'(by omega)).ptCnt < 2 ^ 32)
    (h4 : (pcs[i.toNat]'(by omega)).knotStart < 2 ^ 32)
    (h5 : (pcs[i.toNat]'(by omega)).knotCnt < 2 ^ 32)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepPcurveArrayAt dpcp (pcs.take i.toNat) ⋆
           VkabStepPcurveSlots (dpcp + BitVec.ofNat 64 (32 * i.toNat)) (n - i.toNat) ⋆
           (P ⋆ Eq mR)) m) :
    let pc := pcs[i.toNat]'(by omega)
    let p := dpcp + i * 32#64
    let m1 := storeMem m i32 p (BitVec.ofNat 32 pc.faceId)
    let m2 := storeMem m1 i32 (p + 4#64) (BitVec.ofNat 32 pc.deg)
    let m3 := storeMem m2 i32 (p + 8#64) (BitVec.ofNat 32 pc.ptStart)
    let m4 := storeMem m3 i32 (p + 12#64) (BitVec.ofNat 32 pc.ptCnt)
    let m5 := storeMem m4 i32 (p + 16#64) (BitVec.ofNat 32 pc.knotStart)
    let m6 := storeMem m5 i32 (p + 20#64) (BitVec.ofNat 32 pc.knotCnt)
    let m7 := storeMem m6 i64 (p + 24#64) 0#64
    storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
    storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
    storeOk m6 i64 (p + 24#64) ∧
    (∃ Q1, (Q1 ⋆ Eq mR) m1) ∧ (∃ Q2, (Q2 ⋆ Eq mR) m2) ∧ (∃ Q3, (Q3 ⋆ Eq mR) m3) ∧
    (∃ Q4, (Q4 ⋆ Eq mR) m4) ∧ (∃ Q5, (Q5 ⋆ Eq mR) m5) ∧ (∃ Q6, (Q6 ⋆ Eq mR) m6) ∧
    (VkabStepPcurveArrayAt dpcp (pcs.take (i.toNat + 1)) ⋆
     VkabStepPcurveSlots (dpcp + BitVec.ofNat 64 (32 * (i.toNat + 1))) (n - (i.toNat + 1)) ⋆
     (P ⋆ Eq mR)) m7 := by
  have hOff := vkab_bv64_mul_off dpcp i 32
  have hSub : n - i.toNat = (n - (i.toNat + 1)) + 1 := by omega
  rw [hSub] at hm; simp only [VkabStepPcurveSlots] at hm
  let pc := pcs[i.toNat]'(by omega)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, k1, k2, k3, k4, k5, k6, k7⟩ := vkab_pcurveSlot_write_exact
    (BitVec.ofNat 32 pc.faceId) (BitVec.ofNat 32 pc.deg) (BitVec.ofNat 32 pc.ptStart)
    (BitVec.ofNat 32 pc.ptCnt) (BitVec.ofNat 32 pc.knotStart) (BitVec.ofNat 32 pc.knotCnt) 0#64
    (P := VkabStepPcurveArrayAt dpcp (pcs.take i.toNat) ⋆
      VkabStepPcurveSlots (dpcp + BitVec.ofNat 64 (32 * i.toNat) + 32#64) (n - (i.toNat + 1)) ⋆ P)
    (by fperm hm)
  rw [← hOff] at s0 s1 s2 s3 s4 s5 s6 k1 k2 k3 k4 k5 k6
  have hNextOff : dpcp + BitVec.ofNat 64 (32 * i.toNat) + 32#64 =
      dpcp + BitVec.ofNat 64 (32 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨s0, s1, s2, s3, s4, s5, s6, k1, k2, k3, k4, k5, k6, ?_⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepPcurveArrayAt_append,
      List.length_take_of_le (by omega)]
  simp only [VkabStepPcurveArrayAt]; rw [hNextOff] at k7
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% k7 : ((array (t := i32) (dpcp + BitVec.ofNat 64 (32 * i.toNat)) _ ⋆
      cell64 (dpcp + BitVec.ofNat 64 (32 * i.toNat) + 24#64) 0#64) ⋆ _) _)
  have hC : (VkabStepPcurveAt (dpcp + BitVec.ofNat 64 (32 * i.toNat)) pc ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, h4, h5, hma⟩, hmb⟩
  rw [hOff]; fperm hC

private theorem vkab_edgeSlot_write_u32 {p : BitVec 64}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : BitVec 32)
    {P : Mem 64 → Prop} {mR m : Mem 64} (hm : (VkabStepEdgeSlot p ⋆ (P ⋆ Eq mR)) m) :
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
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (∃ Q, (Q ⋆ Eq mR) m4) ∧ (∃ Q, (Q ⋆ Eq mR) m5) ∧ (∃ Q, (Q ⋆ Eq mR) m6) ∧
     (∃ Q, (Q ⋆ Eq mR) m7) ∧ (∃ Q, (Q ⋆ Eq mR) m8) ∧ (∃ Q, (Q ⋆ Eq mR) m9) ∧
     (∃ Q, (Q ⋆ Eq mR) m10) ∧ (∃ Q, (Q ⋆ Eq mR) m11) ∧ (∃ Q, (Q ⋆ Eq mR) m12) ∧
     ∃ w64 : List (BitVec 64), w64.length = 11 ∧
       (array64 (p + 56#64) w64 ⋆
        (array (t := i32) p [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] ⋆
         P ⋆ Eq mR)) m14) := by
  obtain ⟨mS, mRest, hu, hdj, ⟨w32, w64, hw14, hw11, hSlot⟩, hRest⟩ := sep_iff.mp hm
  have hm0 : (array (t := i32) p w32 ⋆ (array64 (p + 56#64) w64 ⋆ (P ⋆ Eq mR))) m := by
    have h1 := sep_iff.mpr ⟨mS, mRest, hu, hdj, hSlot, hRest⟩; fperm h1
  obtain ⟨s0, h1⟩ := vkab_array32_store (i := 0) (by omega) v0 hm0
  rw [show p + BitVec.ofNat 64 (4 * 0) = p by simp] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_array32_store (i := 1) (by simp [hw14]) v1 h1
  obtain ⟨s2, h3⟩ := vkab_array32_store (i := 2) (by simp [hw14]) v2 h2
  obtain ⟨s3, h4⟩ := vkab_array32_store (i := 3) (by simp [hw14]) v3 h3
  obtain ⟨s4, h5⟩ := vkab_array32_store (i := 4) (by simp [hw14]) v4 h4
  obtain ⟨s5, h6⟩ := vkab_array32_store (i := 5) (by simp [hw14]) v5 h5
  obtain ⟨s6, h7⟩ := vkab_array32_store (i := 6) (by simp [hw14]) v6 h6
  obtain ⟨s7, h8⟩ := vkab_array32_store (i := 7) (by simp [hw14]) v7 h7
  obtain ⟨s8, h9⟩ := vkab_array32_store (i := 8) (by simp [hw14]) v8 h8
  obtain ⟨s9, h10⟩ := vkab_array32_store (i := 9) (by simp [hw14]) v9 h9
  obtain ⟨s10, h11⟩ := vkab_array32_store (i := 10) (by simp [hw14]) v10 h10
  obtain ⟨s11, h12⟩ := vkab_array32_store (i := 11) (by simp [hw14]) v11 h11
  obtain ⟨s12, h13⟩ := vkab_array32_store (i := 12) (by simp [hw14]) v12 h12
  obtain ⟨s13, h14⟩ := vkab_array32_store (i := 13) (by simp [hw14]) v13 h13
  have hwEq :
      ((((((((((((((w32.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6
        ).set 7 v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11).set 12 v12).set 13 v13) =
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] := by
    rcases w32 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6,
      _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      <;> simp at hw14; rfl
  rw [hwEq] at h14
  exact ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩,
    ⟨⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, ⟨_, by fperm h3⟩, ⟨_, by fperm h4⟩,
     ⟨_, by fperm h5⟩, ⟨_, by fperm h6⟩, ⟨_, by fperm h7⟩, ⟨_, by fperm h8⟩,
     ⟨_, by fperm h9⟩, ⟨_, by fperm h10⟩, ⟨_, by fperm h11⟩, ⟨_, by fperm h12⟩,
     w64, hw11, by fperm h14⟩⟩

private theorem vkab_edgeSlot_write_u64 {p : BitVec 64} {w64 : List (BitVec 64)}
    (hw11 : w64.length = 11) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 : BitVec 64)
    {P : Mem 64 → Prop} {mR m : Mem 64} (hm : (array64 (p + 56#64) w64 ⋆ (P ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 (p + 56#64) q0; let m2 := storeMem m1 i64 (p + 64#64) q1
    let m3 := storeMem m2 i64 (p + 72#64) q2; let m4 := storeMem m3 i64 (p + 80#64) q3
    let m5 := storeMem m4 i64 (p + 88#64) q4; let m6 := storeMem m5 i64 (p + 96#64) q5
    let m7 := storeMem m6 i64 (p + 104#64) q6; let m8 := storeMem m7 i64 (p + 112#64) q7
    let m9 := storeMem m8 i64 (p + 120#64) q8; let m10 := storeMem m9 i64 (p + 128#64) q9
    let m11 := storeMem m10 i64 (p + 136#64) q10
    (storeOk m i64 (p + 56#64) ∧ storeOk m1 i64 (p + 64#64) ∧ storeOk m2 i64 (p + 72#64) ∧
     storeOk m3 i64 (p + 80#64) ∧ storeOk m4 i64 (p + 88#64) ∧ storeOk m5 i64 (p + 96#64) ∧
     storeOk m6 i64 (p + 104#64) ∧ storeOk m7 i64 (p + 112#64) ∧ storeOk m8 i64 (p + 120#64) ∧
     storeOk m9 i64 (p + 128#64) ∧ storeOk m10 i64 (p + 136#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (∃ Q, (Q ⋆ Eq mR) m4) ∧ (∃ Q, (Q ⋆ Eq mR) m5) ∧ (∃ Q, (Q ⋆ Eq mR) m6) ∧
     (∃ Q, (Q ⋆ Eq mR) m7) ∧ (∃ Q, (Q ⋆ Eq mR) m8) ∧ (∃ Q, (Q ⋆ Eq mR) m9) ∧
     (∃ Q, (Q ⋆ Eq mR) m10) ∧
     (array64 (p + 56#64) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10] ⋆ (P ⋆ Eq mR)) m11) := by
  have ha := fun (k : Nat) => show p + 56#64 + BitVec.ofNat 64 (8 * k) =
    p + BitVec.ofNat 64 (56 + 8 * k) by rw [BitVec.add_assoc]; congr 1; wnf_omega
  obtain ⟨s0, h1⟩ := vkab_array64_store (i := 0) (by omega) q0 hm; rw [ha 0] at s0 h1
  obtain ⟨s1, h2⟩ := vkab_array64_store (i := 1) (by simp [hw11]) q1 h1; rw [ha 1] at s1 h2
  obtain ⟨s2, h3⟩ := vkab_array64_store (i := 2) (by simp [hw11]) q2 h2; rw [ha 2] at s2 h3
  obtain ⟨s3, h4⟩ := vkab_array64_store (i := 3) (by simp [hw11]) q3 h3; rw [ha 3] at s3 h4
  obtain ⟨s4, h5⟩ := vkab_array64_store (i := 4) (by simp [hw11]) q4 h4; rw [ha 4] at s4 h5
  obtain ⟨s5, h6⟩ := vkab_array64_store (i := 5) (by simp [hw11]) q5 h5; rw [ha 5] at s5 h6
  obtain ⟨s6, h7⟩ := vkab_array64_store (i := 6) (by simp [hw11]) q6 h6; rw [ha 6] at s6 h7
  obtain ⟨s7, h8⟩ := vkab_array64_store (i := 7) (by simp [hw11]) q7 h7; rw [ha 7] at s7 h8
  obtain ⟨s8, h9⟩ := vkab_array64_store (i := 8) (by simp [hw11]) q8 h8; rw [ha 8] at s8 h9
  obtain ⟨s9, h10⟩ := vkab_array64_store (i := 9) (by simp [hw11]) q9 h9; rw [ha 9] at s9 h10
  obtain ⟨s10, h11⟩ := vkab_array64_store (i := 10) (by simp [hw11]) q10 h10; rw [ha 10] at s10 h11
  have hwEq :
      (((((((((((w64.set 0 q0).set 1 q1).set 2 q2).set 3 q3).set 4 q4).set 5 q5).set 6 q6
        ).set 7 q7).set 8 q8).set 9 q9).set 10 q10) =
      [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10] := by
    rcases w64 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6,
      _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      <;> simp at hw11; rfl
  rw [hwEq] at h11
  exact ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩,
    ⟨⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, ⟨_, by fperm h3⟩, ⟨_, by fperm h4⟩,
     ⟨_, by fperm h5⟩, ⟨_, by fperm h6⟩, ⟨_, by fperm h7⟩, ⟨_, by fperm h8⟩,
     ⟨_, by fperm h9⟩, ⟨_, by fperm h10⟩, h11⟩⟩

private theorem vkab_pack_edge_step {dep i : BitVec 64} {sh : VkabShellModel} {n : Nat}
    (hLen : sh.edges.length = n) (hi : i.toNat < n) (hnMax : n ≤ 16384)
    (hBds : let e := sh.edges[i.toNat]'(by omega)
      e.curveKind < 2 ^ 32 ∧ e.vStart < 2 ^ 32 ∧ e.vEnd < 2 ^ 32 ∧ e.hePos < 2 ^ 32 ∧
      e.heNeg < 2 ^ 32 ∧ e.bsDeg < 2 ^ 32 ∧ e.bsCtrlSt < 2 ^ 32 ∧ e.bsCtrlCnt < 2 ^ 32 ∧
      e.bsKnotSt < 2 ^ 32 ∧ e.bsKnotCnt < 2 ^ 32 ∧ e.pcStart < 2 ^ 32 ∧ e.pcCnt < 2 ^ 32 ∧
      e.param0S < 2 ^ 64 ∧ e.param1S < 2 ^ 64 ∧
      vkabInI64 e.frame.orig.xS ∧ vkabInI64 e.frame.orig.yS ∧ vkabInI64 e.frame.orig.zS ∧
      vkabInI64 e.frame.ax.xS ∧ vkabInI64 e.frame.ax.yS ∧ vkabInI64 e.frame.ax.zS ∧
      vkabInI64 e.frame.refDir.xS ∧ vkabInI64 e.frame.refDir.yS ∧ vkabInI64 e.frame.refDir.zS)
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkabStepEdgeArrayAt dep ((vkabPackStepV3Edges sh).take i.toNat) ⋆
           VkabStepEdgeSlots (dep + BitVec.ofNat 64 (144 * i.toNat)) (n - i.toNat) ⋆
           (P ⋆ Eq mR)) m) :
    let ed := sh.edges[i.toNat]'(by omega)
    let p := dep + i * 144#64
    let m1 := storeMem m i32 p (BitVec.truncate 32 i)
    let m2 := storeMem m1 i32 (p + 4#64) (BitVec.ofNat 32 ed.curveKind)
    let m3 := storeMem m2 i32 (p + 8#64) (BitVec.ofNat 32 ed.vStart)
    let m4 := storeMem m3 i32 (p + 12#64) (BitVec.ofNat 32 ed.vEnd)
    let m5 := storeMem m4 i32 (p + 16#64) (BitVec.ofNat 32 ed.hePos)
    let m6 := storeMem m5 i32 (p + 20#64) (BitVec.ofNat 32 ed.heNeg)
    let m7 := storeMem m6 i32 (p + 24#64) (BitVec.ofNat 32 ed.bsDeg)
    let m8 := storeMem m7 i32 (p + 28#64) (BitVec.ofNat 32 ed.bsCtrlSt)
    let m9 := storeMem m8 i32 (p + 32#64) (BitVec.ofNat 32 ed.bsCtrlCnt)
    let m10 := storeMem m9 i32 (p + 36#64) (BitVec.ofNat 32 ed.bsKnotSt)
    let m11 := storeMem m10 i32 (p + 40#64) (BitVec.ofNat 32 ed.bsKnotCnt)
    let m12 := storeMem m11 i32 (p + 44#64) (BitVec.ofNat 32 ed.pcStart)
    let m13 := storeMem m12 i32 (p + 48#64) (BitVec.ofNat 32 ed.pcCnt)
    let m14 := storeMem m13 i32 (p + 52#64) 0#32
    let n1 := storeMem m14 i64 (p + 56#64) (BitVec.ofInt 64 ed.frame.orig.xS)
    let n2 := storeMem n1 i64 (p + 64#64) (BitVec.ofInt 64 ed.frame.orig.yS)
    let n3 := storeMem n2 i64 (p + 72#64) (BitVec.ofInt 64 ed.frame.orig.zS)
    let n4 := storeMem n3 i64 (p + 80#64) (BitVec.ofInt 64 ed.frame.ax.xS)
    let n5 := storeMem n4 i64 (p + 88#64) (BitVec.ofInt 64 ed.frame.ax.yS)
    let n6 := storeMem n5 i64 (p + 96#64) (BitVec.ofInt 64 ed.frame.ax.zS)
    let n7 := storeMem n6 i64 (p + 104#64) (BitVec.ofInt 64 ed.frame.refDir.xS)
    let n8 := storeMem n7 i64 (p + 112#64) (BitVec.ofInt 64 ed.frame.refDir.yS)
    let n9 := storeMem n8 i64 (p + 120#64) (BitVec.ofInt 64 ed.frame.refDir.zS)
    let n10 := storeMem n9 i64 (p + 128#64) (BitVec.ofNat 64 ed.param0S)
    let n11 := storeMem n10 i64 (p + 136#64) (BitVec.ofNat 64 ed.param1S)
    (storeOk m i32 p ∧ storeOk m1 i32 (p + 4#64) ∧ storeOk m2 i32 (p + 8#64) ∧
     storeOk m3 i32 (p + 12#64) ∧ storeOk m4 i32 (p + 16#64) ∧ storeOk m5 i32 (p + 20#64) ∧
     storeOk m6 i32 (p + 24#64) ∧ storeOk m7 i32 (p + 28#64) ∧ storeOk m8 i32 (p + 32#64) ∧
     storeOk m9 i32 (p + 36#64) ∧ storeOk m10 i32 (p + 40#64) ∧ storeOk m11 i32 (p + 44#64) ∧
     storeOk m12 i32 (p + 48#64) ∧ storeOk m13 i32 (p + 52#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) m1) ∧ (∃ Q, (Q ⋆ Eq mR) m2) ∧ (∃ Q, (Q ⋆ Eq mR) m3) ∧
     (∃ Q, (Q ⋆ Eq mR) m4) ∧ (∃ Q, (Q ⋆ Eq mR) m5) ∧ (∃ Q, (Q ⋆ Eq mR) m6) ∧
     (∃ Q, (Q ⋆ Eq mR) m7) ∧ (∃ Q, (Q ⋆ Eq mR) m8) ∧ (∃ Q, (Q ⋆ Eq mR) m9) ∧
     (∃ Q, (Q ⋆ Eq mR) m10) ∧ (∃ Q, (Q ⋆ Eq mR) m11) ∧ (∃ Q, (Q ⋆ Eq mR) m12) ∧
     (∃ Q, (Q ⋆ Eq mR) m14)) ∧
    (storeOk m14 i64 (p + 56#64) ∧ storeOk n1 i64 (p + 64#64) ∧ storeOk n2 i64 (p + 72#64) ∧
     storeOk n3 i64 (p + 80#64) ∧ storeOk n4 i64 (p + 88#64) ∧ storeOk n5 i64 (p + 96#64) ∧
     storeOk n6 i64 (p + 104#64) ∧ storeOk n7 i64 (p + 112#64) ∧ storeOk n8 i64 (p + 120#64) ∧
     storeOk n9 i64 (p + 128#64) ∧ storeOk n10 i64 (p + 136#64)) ∧
    ((∃ Q, (Q ⋆ Eq mR) n1) ∧ (∃ Q, (Q ⋆ Eq mR) n2) ∧ (∃ Q, (Q ⋆ Eq mR) n3) ∧
     (∃ Q, (Q ⋆ Eq mR) n4) ∧ (∃ Q, (Q ⋆ Eq mR) n5) ∧ (∃ Q, (Q ⋆ Eq mR) n6) ∧
     (∃ Q, (Q ⋆ Eq mR) n7) ∧ (∃ Q, (Q ⋆ Eq mR) n8) ∧ (∃ Q, (Q ⋆ Eq mR) n9) ∧
     (∃ Q, (Q ⋆ Eq mR) n10) ∧
     (VkabStepEdgeArrayAt dep ((vkabPackStepV3Edges sh).take (i.toNat + 1)) ⋆
      VkabStepEdgeSlots (dep + BitVec.ofNat 64 (144 * (i.toNat + 1))) (n - (i.toNat + 1)) ⋆
      (P ⋆ Eq mR)) n11) := by
  have hOff := vkab_bv64_mul_off dep i 144
  have hSub : n - i.toNat = (n - (i.toNat + 1)) + 1 := by omega
  rw [hSub] at hm; simp only [VkabStepEdgeSlots] at hm
  let ed := sh.edges[i.toNat]'(by omega)
  let Rest := VkabStepEdgeArrayAt dep ((vkabPackStepV3Edges sh).take i.toNat) ⋆
    VkabStepEdgeSlots (dep + BitVec.ofNat 64 (144 * i.toNat) + 144#64) (n - (i.toNat + 1)) ⋆ P
  obtain ⟨hSt32, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, w64, hw11, hM14⟩⟩ :=
    vkab_edgeSlot_write_u32 (BitVec.truncate 32 i)
      (BitVec.ofNat 32 ed.curveKind) (BitVec.ofNat 32 ed.vStart) (BitVec.ofNat 32 ed.vEnd)
      (BitVec.ofNat 32 ed.hePos) (BitVec.ofNat 32 ed.heNeg) (BitVec.ofNat 32 ed.bsDeg)
      (BitVec.ofNat 32 ed.bsCtrlSt) (BitVec.ofNat 32 ed.bsCtrlCnt) (BitVec.ofNat 32 ed.bsKnotSt)
      (BitVec.ofNat 32 ed.bsKnotCnt) (BitVec.ofNat 32 ed.pcStart) (BitVec.ofNat 32 ed.pcCnt) 0#32
      (P := Rest) (by fperm hm)
  obtain ⟨hSt64, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, hN11⟩⟩ :=
    vkab_edgeSlot_write_u64 hw11 (BitVec.ofInt 64 ed.frame.orig.xS)
      (BitVec.ofInt 64 ed.frame.orig.yS) (BitVec.ofInt 64 ed.frame.orig.zS)
      (BitVec.ofInt 64 ed.frame.ax.xS) (BitVec.ofInt 64 ed.frame.ax.yS)
      (BitVec.ofInt 64 ed.frame.ax.zS) (BitVec.ofInt 64 ed.frame.refDir.xS)
      (BitVec.ofInt 64 ed.frame.refDir.yS) (BitVec.ofInt 64 ed.frame.refDir.zS)
      (BitVec.ofNat 64 ed.param0S) (BitVec.ofNat 64 ed.param1S)
      (P := array (t := i32) (dep + BitVec.ofNat 64 (144 * i.toNat)) _ ⋆ Rest) (by fperm hM14)
  have hM14' : ((array64 (dep + BitVec.ofNat 64 (144 * i.toNat) + 56#64) w64 ⋆
      array (t := i32) (dep + BitVec.ofNat 64 (144 * i.toNat)) _ ⋆ Rest) ⋆ Eq mR) _ := fperm% hM14
  have hM14Eq : ∃ Q, (Q ⋆ Eq mR) _ := ⟨_, hM14'⟩
  rw [← hOff] at hSt32 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 hM14Eq
  rw [← hOff] at hSt64 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
  have hPLen : (vkabPackStepV3Edges sh).length = n := by simp [vkabPackStepV3Edges, hLen]
  have hElem : (vkabPackStepV3Edges sh)[i.toNat]'(by omega) =
      { ed with geomEdgeId := i.toNat } := by
    simp only [vkabPackStepV3Edges, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hTr : BitVec.truncate 32 i = BitVec.ofNat 32 i.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [vkab_bv64_toNat_trunc32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hNextOff : dep + BitVec.ofNat 64 (144 * i.toNat) + 144#64 =
      dep + BitVec.ofNat 64 (144 * (i.toNat + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  refine ⟨hSt32, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hM14Eq⟩,
    hSt64, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, ?_⟩⟩
  rw [List.take_succ_eq_append_getElem (by omega), vkab_stepEdgeArrayAt_append,
      List.length_take_of_le (by omega), hElem]
  simp only [VkabStepEdgeArrayAt]
  rcases hBds with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, b18, b19, b20, b21, b22, b23⟩
  obtain ⟨ma, mb, hu, hdj, hma, hmb⟩ := sep_iff.mp
    (fperm% hN11 : ((array (t := i32) (dep + BitVec.ofNat 64 (144 * i.toNat)) _ ⋆
      array64 (dep + BitVec.ofNat 64 (144 * i.toNat) + 56#64) _) ⋆ _) _)
  rw [hTr] at hma
  have hAt : VkabStepEdgeAt (dep + BitVec.ofNat 64 (144 * i.toNat))
      { ed with geomEdgeId := i.toNat } ma :=
    ⟨Nat.lt_of_lt_of_le hi (Nat.le_trans hnMax (by decide)),
     b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
     b15, b16, b17, b18, b19, b20, b21, b22, b23, hma⟩
  have hC : (VkabStepEdgeAt (dep + BitVec.ofNat 64 (144 * i.toNat))
      { ed with geomEdgeId := i.toNat } ⋆ _) _ :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hmb⟩
  dsimp only [Rest] at hC; rw [hNextOff] at hC; rw [hOff]; fperm hC

private theorem vkab_pack_geom_finish {sbPtr dvp dcp dkp dp2p dpcp dep : BitVec 64}
    {sh : VkabShellModel} {R : Mem 64 → Prop} {mR ml6 : Mem 64}
    (hRm : R mR) (hdvpNe : dvp ≠ 0#64) (hdepNe : dep ≠ 0#64)
    (hdcpNe : 0 < sh.hdr.nCtrlPts → dcp ≠ 0#64) (hdkpNe : 0 < sh.hdr.nKnots → dkp ≠ 0#64)
    (hdp2pNe : 0 < sh.hdr.nPcurvePts → dp2p ≠ 0#64) (hdpcpNe : 0 < sh.hdr.nPcurves → dpcp ≠ 0#64)
    (hlc : sh.ctrlPts.length = sh.hdr.nCtrlPts) (hlk : sh.knots.length = sh.hdr.nKnots)
    (hlp2 : sh.pcurvePts.length = sh.hdr.nPcurvePts) (hlpc : sh.pcurves.length = sh.hdr.nPcurves)
    (ldvp : loadVal mR i64 sbPtr = some dvp) (ldcp : loadVal mR i64 (sbPtr + 16#64) = some dcp)
    (ldkp : loadVal mR i64 (sbPtr + 32#64) = some dkp)
    (ldp2p : loadVal mR i64 (sbPtr + 48#64) = some dp2p)
    (ldpcp : loadVal mR i64 (sbPtr + 64#64) = some dpcp)
    (ldep : loadVal mR i64 (sbPtr + 80#64) = some dep)
    (hMem : (VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
             VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆ VkabStepKnotArrayAt dkp sh.knots ⋆
             VkabStepPt2ArrayAt dp2p sh.pcurvePts ⋆ VkabStepPcurveArrayAt dpcp sh.pcurves ⋆
             VkabStepEdgeArrayAt dep (vkabPackStepV3Edges sh) ⋆ Eq mR) ml6) :
    VkabStepV3PackedGeomAt sbPtr sh R ml6 :=
  ⟨dvp, dcp, dkp, dp2p, dpcp, dep, hdvpNe, hdepNe,
   fun h => hdcpNe (hlc ▸ h), fun h => hdkpNe (hlk ▸ h),
   fun h => hdp2pNe (hlp2 ▸ h), fun h => hdpcpNe (hlpc ▸ h),
   vkab_load64_of_eq (fperm% hMem) ldvp, vkab_load64_of_eq (fperm% hMem) ldcp,
   vkab_load64_of_eq (fperm% hMem) ldkp, vkab_load64_of_eq (fperm% hMem) ldp2p,
   vkab_load64_of_eq (fperm% hMem) ldpcp, vkab_load64_of_eq (fperm% hMem) ldep,
   vkab_thaw_eq hRm (fperm% hMem)⟩

/-! ## 3. Function `24`: `brep_vkab_pack_step_v3_geom_wp` -/

/-- 24. `brep_vkab_pack_step_v3_geom_wp` (Tier-1 geometry packer to `VkabStepV3PackedGeomAt`). -/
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
        rc = 1#64 ∧ VkabStepV3PackedGeomAt sbPtr sh R m') →
      (¬ (sh.hdr.nVerts ≤ vCap ∧ sh.hdr.nCtrlPts ≤ cCap ∧ sh.hdr.nKnots ≤ kCap ∧
          sh.hdr.nPcurvePts ≤ p2Cap ∧ sh.hdr.nPcurves ≤ pcCap ∧ sh.hdr.nEdges ≤ eCap) →
        rc = 5#64 ∧ m' = m) → Q (rc, ()) m') := ⟨hQ⟩; clear hQ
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
          let Rest1 := VkabWord64Slots dcp (4 * sh.hdr.nCtrlPts) ⋆
            VkabWord64Slots dkp (2 * sh.hdr.nKnots) ⋆ VkabWord64Slots dp2p (2 * sh.hdr.nPcurvePts) ⋆
            VkabStepPcurveSlots dpcp sh.hdr.nPcurves ⋆ VkabStepEdgeSlots dep sh.hdr.nEdges
          fsteps_straight
          floop_inv (inv := fun (i, ()) ml => i.toNat ≤ sh.hdr.nVerts ∧
              (VkabStepVertArrayAt dvp ((vkabPackStepV3Verts sh).take i.toNat) ⋆
               VkabWord64Slots (dvp + BitVec.ofNat 64 (32 * i.toNat))
                 (4 * (sh.hdr.nVerts - i.toNat)) ⋆ Rest1 ⋆ Eq mR) ml)
            (μ := fun (i, ()) => sh.hdr.nVerts - i.toNat)
          · fjump; refine ⟨Nat.zero_le _, ?_⟩
            simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
              VkabStepVertArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMem0
          · rename_i ml ih hiLe hMemI
            fsteps_straight; fguard => hiLt hiDone
            · rw [vkab_bv64_ofNat_toNat hnv] at hiLt
              have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
              rcases hVerts i.toNat (by omega) with ⟨_, hx, hy, hz, _, lx, ly, lz⟩
              rw [← vkab_bv64_mul_off svp i 32] at lx ly lz
              obtain ⟨s0, s1, s2, s3, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, h4⟩ :=
                vkab_pack_vert_step hlv hiLt hx hy hz (fperm% hMemI)
              fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI) ldvp
              fsteps_straight; apply vkab_wp_store64 s0
              fsteps_straight; apply vkab_wp_ld64_eq h1 ldvp
              fsteps_straight; apply vkab_wp_ld64_eq h1 lsvp
              fsteps_straight; apply vkab_wp_ld64_eq h1 lx; fsteps_straight
              apply vkab_wp_store64 s1
              fsteps_straight; apply vkab_wp_ld64_eq h2 ldvp
              fsteps_straight; apply vkab_wp_ld64_eq h2 lsvp
              fsteps_straight; apply vkab_wp_ld64_eq h2 ly; fsteps_straight
              apply vkab_wp_store64 s2
              fsteps_straight; apply vkab_wp_ld64_eq h3 ldvp
              fsteps_straight; apply vkab_wp_ld64_eq h3 lsvp
              fsteps_straight; apply vkab_wp_ld64_eq h3 lz; fsteps_straight
              apply vkab_wp_store64 s3; fsteps_straight; fjump
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; exact ⟨by omega, by fperm h4⟩
            · rw [vkab_bv64_ofNat_toNat hnv] at hiDone
              have hiEnd : i.toNat = sh.hdr.nVerts := by omega
              rw [hiEnd, Nat.sub_self, List.take_of_length_le (by simp [vkabPackStepV3Verts, hlv])]
                at hMemI
              simp only [VkabWord64Slots] at hMemI
              let Rest2 := VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
                VkabWord64Slots dkp (2 * sh.hdr.nKnots) ⋆
                VkabWord64Slots dp2p (2 * sh.hdr.nPcurvePts) ⋆
                VkabStepPcurveSlots dpcp sh.hdr.nPcurves ⋆ VkabStepEdgeSlots dep sh.hdr.nEdges
              fsteps_straight
              floop_inv (inv := fun (i, ()) ml2 => i.toNat ≤ sh.hdr.nCtrlPts ∧
                  (VkabStepCtrlPtArrayAt dcp (sh.ctrlPts.take i.toNat) ⋆
                   VkabWord64Slots (dcp + BitVec.ofNat 64 (32 * i.toNat))
                     (4 * (sh.hdr.nCtrlPts - i.toNat)) ⋆ Rest2 ⋆ Eq mR) ml2)
                (μ := fun (i, ()) => sh.hdr.nCtrlPts - i.toNat)
              · fjump; refine ⟨Nat.zero_le _, ?_⟩
                simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                  VkabStepCtrlPtArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMemI
              · rename_i ml2 ih hiLe hMemI2
                fsteps_straight; fguard => hiLt hiDone
                · rw [vkab_bv64_ofNat_toNat hnc] at hiLt
                  have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                  rcases hCtrls i.toNat (by omega) with ⟨hx, hy, hz, hw, lx, ly, lz, lw⟩
                  rw [← vkab_bv64_mul_off scp i 32] at lx ly lz lw
                  obtain ⟨s0, s1, s2, s3, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, h4⟩ :=
                    vkab_pack_ctrl_step hlc hiLt hx hy hz hw (fperm% hMemI2)
                  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI2) ldcp
                  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI2) lscp
                  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI2) lx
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
                  · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; exact ⟨by omega, by fperm h4⟩
                · rw [vkab_bv64_ofNat_toNat hnc] at hiDone
                  have hiEnd : i.toNat = sh.hdr.nCtrlPts := by omega
                  rw [hiEnd, Nat.sub_self, List.take_of_length_le (by omega)] at hMemI2
                  simp only [VkabWord64Slots] at hMemI2
                  let Rest3 := VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
                    VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆
                    VkabWord64Slots dp2p (2 * sh.hdr.nPcurvePts) ⋆
                    VkabStepPcurveSlots dpcp sh.hdr.nPcurves ⋆ VkabStepEdgeSlots dep sh.hdr.nEdges
                  fsteps_straight
                  floop_inv (inv := fun (i, ()) ml3 => i.toNat ≤ sh.hdr.nKnots ∧
                      (VkabStepKnotArrayAt dkp (sh.knots.take i.toNat) ⋆
                       VkabWord64Slots (dkp + BitVec.ofNat 64 (16 * i.toNat))
                         (2 * (sh.hdr.nKnots - i.toNat)) ⋆ Rest3 ⋆ Eq mR) ml3)
                    (μ := fun (i, ()) => sh.hdr.nKnots - i.toNat)
                  · fjump; refine ⟨Nat.zero_le _, ?_⟩
                    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                      VkabStepKnotArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
                    fperm hMemI2
                  · rename_i ml3 ih hiLe hMemI3
                    fsteps_straight; fguard => hiLt hiDone
                    · rw [vkab_bv64_ofNat_toNat hnk] at hiLt
                      have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                      rcases hKnots i.toNat (by omega) with ⟨hu, hm, lu, lm⟩
                      rw [← vkab_bv64_mul_off skp i 16] at lu lm
                      obtain ⟨s0, s1, ⟨_, h1⟩, h2⟩ :=
                        vkab_pack_knot_step hlk hiLt hu hm (fperm% hMemI3)
                      fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) ldkp
                      fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lskp
                      fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI3) lu
                      fsteps_straight; apply vkab_wp_store64 s0
                      fsteps_straight; apply vkab_wp_ld64_eq h1 ldkp
                      fsteps_straight; apply vkab_wp_ld64_eq h1 lskp
                      fsteps_straight; apply vkab_wp_ld64_eq h1 lm
                      fsteps_straight; apply vkab_wp_store64 s1; fsteps_straight; fjump
                      · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                      · rw [show (i + 1).toNat = i.toNat + 1 from hi1]
                        exact ⟨by omega, by fperm h2⟩
                    · rw [vkab_bv64_ofNat_toNat hnk] at hiDone
                      have hiEnd : i.toNat = sh.hdr.nKnots := by omega
                      rw [hiEnd, Nat.sub_self, List.take_of_length_le (by omega)] at hMemI3
                      simp only [VkabWord64Slots] at hMemI3
                      let Rest4 := VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
                        VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆ VkabStepKnotArrayAt dkp sh.knots ⋆
                        VkabStepPcurveSlots dpcp sh.hdr.nPcurves ⋆
                        VkabStepEdgeSlots dep sh.hdr.nEdges
                      fsteps_straight
                      floop_inv (inv := fun (i, ()) ml4 => i.toNat ≤ sh.hdr.nPcurvePts ∧
                          (VkabStepPt2ArrayAt dp2p (sh.pcurvePts.take i.toNat) ⋆
                           VkabWord64Slots (dp2p + BitVec.ofNat 64 (16 * i.toNat))
                             (2 * (sh.hdr.nPcurvePts - i.toNat)) ⋆ Rest4 ⋆ Eq mR) ml4)
                        (μ := fun (i, ()) => sh.hdr.nPcurvePts - i.toNat)
                      · fjump; refine ⟨Nat.zero_le _, ?_⟩
                        simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                          VkabStepPt2ArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
                        fperm hMemI3
                      · rename_i ml4 ih hiLe hMemI4
                        fsteps_straight; fguard => hiLt hiDone
                        · rw [vkab_bv64_ofNat_toNat hnp2] at hiLt
                          have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                          rcases hPt2s i.toNat (by omega) with ⟨hu, hv, lu, lv⟩
                          rw [← vkab_bv64_mul_off sp2p i 16] at lu lv
                          obtain ⟨s0, s1, ⟨_, h1⟩, h2⟩ :=
                            vkab_pack_pt2_step hlp2 hiLt hu hv (fperm% hMemI4)
                          fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI4) ldp2p
                          fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI4) lsp2p
                          fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI4) lu
                          fsteps_straight; apply vkab_wp_store64 s0
                          fsteps_straight; apply vkab_wp_ld64_eq h1 ldp2p
                          fsteps_straight; apply vkab_wp_ld64_eq h1 lsp2p
                          fsteps_straight; apply vkab_wp_ld64_eq h1 lv
                          fsteps_straight; apply vkab_wp_store64 s1; fsteps_straight; fjump
                          · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                          · rw [show (i + 1).toNat = i.toNat + 1 from hi1]
                            exact ⟨by omega, by fperm h2⟩
                        · rw [vkab_bv64_ofNat_toNat hnp2] at hiDone
                          have hiEnd : i.toNat = sh.hdr.nPcurvePts := by omega
                          rw [hiEnd, Nat.sub_self, List.take_of_length_le (by omega)] at hMemI4
                          simp only [VkabWord64Slots] at hMemI4
                          let Rest5 := VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
                            VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆
                            VkabStepKnotArrayAt dkp sh.knots ⋆
                            VkabStepPt2ArrayAt dp2p sh.pcurvePts ⋆
                            VkabStepEdgeSlots dep sh.hdr.nEdges
                          fsteps_straight
                          floop_inv (inv := fun (i, ()) ml5 => i.toNat ≤ sh.hdr.nPcurves ∧
                              (VkabStepPcurveArrayAt dpcp (sh.pcurves.take i.toNat) ⋆
                               VkabStepPcurveSlots (dpcp + BitVec.ofNat 64 (32 * i.toNat))
                                 (sh.hdr.nPcurves - i.toNat) ⋆ Rest5 ⋆ Eq mR) ml5)
                            (μ := fun (i, ()) => sh.hdr.nPcurves - i.toNat)
                          · fjump; refine ⟨Nat.zero_le _, ?_⟩
                            simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                              VkabStepPcurveArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
                            fperm hMemI4
                          · rename_i ml5 ih hiLe hMemI5
                            fsteps_straight; fguard => hiLt hiDone
                            · rw [vkab_bv64_ofNat_toNat hnpc] at hiLt
                              have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                              rcases hPcs i.toNat (by omega) with
                                ⟨b0, b1, b2, b3, b4, b5, l0, l1, l2, l3, l4, l5⟩
                              rw [← vkab_bv64_mul_off spcp i 32] at l0 l1 l2 l3 l4 l5
                              obtain ⟨s0, s1, s2, s3, s4, s5, s6,
                                ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, h7⟩ :=
                                vkab_pack_pcurve_step hlpc hiLt b0 b1 b2 b3 b4 b5 (fperm% hMemI5)
                              fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI5) ldpcp
                              fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI5) lspcp
                              fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemI5) l0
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
                              · rw [show (i + 1).toNat = i.toNat + 1 from hi1]
                                exact ⟨by omega, by fperm h7⟩
                            · rw [vkab_bv64_ofNat_toNat hnpc] at hiDone
                              have hiEnd : i.toNat = sh.hdr.nPcurves := by omega
                              rw [hiEnd, Nat.sub_self, List.take_of_length_le (by omega)] at hMemI5
                              simp only [VkabStepPcurveSlots] at hMemI5
                              let Rest6 := VkabStepVertArrayAt dvp (vkabPackStepV3Verts sh) ⋆
                                VkabStepCtrlPtArrayAt dcp sh.ctrlPts ⋆
                                VkabStepKnotArrayAt dkp sh.knots ⋆
                                VkabStepPt2ArrayAt dp2p sh.pcurvePts ⋆
                                VkabStepPcurveArrayAt dpcp sh.pcurves
                              fsteps_straight
                              floop_inv (inv := fun (i, ()) ml6 => i.toNat ≤ sh.hdr.nEdges ∧
                                  (VkabStepEdgeArrayAt dep ((vkabPackStepV3Edges sh).take i.toNat) ⋆
                                   VkabStepEdgeSlots (dep + BitVec.ofNat 64 (144 * i.toNat))
                                     (sh.hdr.nEdges - i.toNat) ⋆ Rest6 ⋆ Eq mR) ml6)
                                (μ := fun (i, ()) => sh.hdr.nEdges - i.toNat)
                              · fjump; refine ⟨Nat.zero_le _, ?_⟩
                                simp only [show (0 : BitVec 64).toNat = 0 from rfl,
                                  List.take_zero, VkabStepEdgeArrayAt, Nat.mul_zero,
                                  BitVec.add_zero, Nat.sub_zero]; fperm hMemI5
                              · rename_i ml6 ih hiLe hMemI6
                                fsteps_straight; fguard => hiLt hiDone
                                · rw [vkab_bv64_ofNat_toNat hne] at hiLt
                                  have hi1 := vkab_bv64_add1_toNat (x := i) (by omega)
                                  rcases hEds i.toNat (by omega) with
                                    ⟨_, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
                                     b15, b16, b17, b18, b19, b20, b21, b22, b23,
                                     _, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11,
                                     l12, lx0, lx1, lx2, lx3, lx4, lx5, lx6, lx7, lx8, lp0, lp1⟩
                                  have hSO := vkab_bv64_mul_off sep i 144
                                  rw [← hSO] at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12
                                  rw [← hSO] at lx0 lx1 lx2 lx3 lx4 lx5 lx6 lx7 lx8 lp0 lp1
                                  obtain ⟨⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
                                    s13⟩, ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩,
                                    ⟨_, h7⟩, ⟨_, h8⟩, ⟨_, h9⟩, ⟨_, h10⟩, ⟨_, h11⟩, ⟨_, h12⟩,
                                    ⟨_, h14⟩⟩,
                                    ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩,
                                    ⟨⟨_, k1⟩, ⟨_, k2⟩, ⟨_, k3⟩, ⟨_, k4⟩, ⟨_, k5⟩, ⟨_, k6⟩,
                                    ⟨_, k7⟩, ⟨_, k8⟩, ⟨_, k9⟩, ⟨_, k10⟩, k11⟩⟩ :=
                                    vkab_pack_edge_step hle hiLt hNEm
                                      ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
                                       b15, b16, b17, b18, b19, b20, b21, b22, b23⟩ (fperm% hMemI6)
                                  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI6) lsep
                                  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemI6) ldep
                                  fsteps_straight; apply vkab_wp_store32 s0; fsteps_straight
                                  apply vkab_wp_ld32_eq h1 l1; fsteps_straight
                                  apply vkab_wp_store32 s1; fsteps_straight
                                  apply vkab_wp_ld32_eq h2 l2; fsteps_straight
                                  apply vkab_wp_store32 s2; fsteps_straight
                                  apply vkab_wp_ld32_eq h3 l3; fsteps_straight
                                  apply vkab_wp_store32 s3; fsteps_straight
                                  apply vkab_wp_ld32_eq h4 l4; fsteps_straight
                                  apply vkab_wp_store32 s4; fsteps_straight
                                  apply vkab_wp_ld32_eq h5 l5; fsteps_straight
                                  apply vkab_wp_store32 s5; fsteps_straight
                                  apply vkab_wp_ld32_eq h6 l6; fsteps_straight
                                  apply vkab_wp_store32 s6; fsteps_straight
                                  apply vkab_wp_ld32_eq h7 l7; fsteps_straight
                                  apply vkab_wp_store32 s7; fsteps_straight
                                  apply vkab_wp_ld32_eq h8 l8; fsteps_straight
                                  apply vkab_wp_store32 s8; fsteps_straight
                                  apply vkab_wp_ld32_eq h9 l9; fsteps_straight
                                  apply vkab_wp_store32 s9; fsteps_straight
                                  apply vkab_wp_ld32_eq h10 l10; fsteps_straight
                                  apply vkab_wp_store32 s10; fsteps_straight
                                  apply vkab_wp_ld32_eq h11 l11; fsteps_straight
                                  apply vkab_wp_store32 s11; fsteps_straight
                                  apply vkab_wp_ld32_eq h12 l12; fsteps_straight
                                  apply vkab_wp_store32 s12; fsteps_straight
                                  apply vkab_wp_store32_arg s13; dsimp only [Arg.val]
                                  fsteps_straight; apply vkab_wp_ld64_eq h14 lx0; fsteps_straight
                                  apply vkab_wp_store64 q0; fsteps_straight
                                  apply vkab_wp_ld64_eq k1 lx1; fsteps_straight
                                  apply vkab_wp_store64 q1; fsteps_straight
                                  apply vkab_wp_ld64_eq k2 lx2; fsteps_straight
                                  apply vkab_wp_store64 q2; fsteps_straight
                                  apply vkab_wp_ld64_eq k3 lx3; fsteps_straight
                                  apply vkab_wp_store64 q3; fsteps_straight
                                  apply vkab_wp_ld64_eq k4 lx4; fsteps_straight
                                  apply vkab_wp_store64 q4; fsteps_straight
                                  apply vkab_wp_ld64_eq k5 lx5; fsteps_straight
                                  apply vkab_wp_store64 q5; fsteps_straight
                                  apply vkab_wp_ld64_eq k6 lx6; fsteps_straight
                                  apply vkab_wp_store64 q6; fsteps_straight
                                  apply vkab_wp_ld64_eq k7 lx7; fsteps_straight
                                  apply vkab_wp_store64 q7; fsteps_straight
                                  apply vkab_wp_ld64_eq k8 lx8; fsteps_straight
                                  apply vkab_wp_store64 q8; fsteps_straight
                                  apply vkab_wp_ld64_eq k9 lp0; fsteps_straight
                                  apply vkab_wp_store64 q9; fsteps_straight
                                  apply vkab_wp_ld64_eq k10 lp1; fsteps_straight
                                  apply vkab_wp_store64 q10; fsteps_straight; fjump
                                  · rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
                                  · rw [show (i + 1).toNat = i.toNat + 1 from hi1]
                                    exact ⟨by omega, by fperm k11⟩
                                · rw [vkab_bv64_ofNat_toNat hne] at hiDone
                                  have hiEnd : i.toNat = sh.hdr.nEdges := by omega
                                  rw [hiEnd, Nat.sub_self,
                                      List.take_of_length_le (by simp [vkabPackStepV3Edges, hle])]
                                    at hMemI6
                                  simp only [VkabStepEdgeSlots] at hMemI6
                                  exact hHold.val 1#64 ml6
                                    (fun _ => ⟨rfl, vkab_pack_geom_finish hRm hdvpNe hdepNe hdcpNe
                                      hdkpNe hdp2pNe hdpcpNe hlc hlk hlp2 hlpc ldvp ldcp ldkp ldp2p
                                      ldpcp ldep (by fperm hMemI6)⟩)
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

#assert_std3 vkab_array64_store
#assert_std3 vkab_loopsOk_max_bounds
#assert_std3 vkab_frame_hdr_bufs
#assert_std3 vkab_pcurveSlot_write_exact
#assert_std3 vkab_pack_step_v3_geom_wp

end LeanQbe.T.Examples.BRep.Proofs
