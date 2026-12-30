/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.HelixSweep
public import LeanQbe.T.Examples.BRep.Spec.HelixSweep
public import LeanQbe.T.Examples.BRep.Proofs.HelixSweepMath
public import LeanQbe.T.Examples.BRep.Proofs.HelixSweepCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.HelixSweepWp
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
# FrameCalc V2.10 Top-Level Export WP Proofs (`Exports 3–5`) for `NativeBRepHelixSweep`
  (`BRep/Proofs/HelixSweepMainWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) Tier-1 total-correctness
WP proofs for the remaining 3 public exports:
11. `hxs_sweep_thread_patch_wp` (**[EXPORT 3]**)
13. `hxs_twist_extrude_patch_wp` (**[EXPORT 4]**)
16. `hxs_eval_helix_aabb_and_seams_wp` (**[EXPORT 5]**)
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
open LeanQbe.T.Examples.BRep.Src.HelixSweep
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Helpers for Exports 3, 4, & 5 -/

private theorem hxs_frame_profile_main {P R : Mem 64 → Prop} {p : BitVec 64} {pr : HxsProfileModel}
  {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → HxsProfileRoAt p pr mR) :
  HxsProfileRoAt p pr m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9⟩

private theorem hxs_frame_twistSpec_main {P R : Mem 64 → Prop} {p : BitVec 64}
  {t : HxsTwistSpecModel} {m : Mem 64} (hm : (P ⋆ R) m)
  (hR : ∀ mR, R mR → HxsTwistSpecRoAt p t mR) : HxsTwistSpecRoAt p t m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩,
    b1, b2, b3, b4, m0, m1', m2', m3⟩
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12⟩,
    b1, b2, b3, b4, loadVal_frame hEq m0, loadVal_frame hEq m1',
    loadVal_frame hEq m2', loadVal_frame hEq m3⟩

private theorem hxs_frame_seg2_main {P R : Mem 64 → Prop} {p : BitVec 64} {g : HxsSeg2Model}
  {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → HxsSeg2RoAt p g mR) :
  HxsSeg2RoAt p g m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨a1, a2, a3, a4, l0, l1, l2, l3⟩
  exact ⟨a1, a2, a3, a4, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3⟩

private theorem hxs_frame_patchArr_main {P R : Mem 64 → Prop} {p : BitVec 64}
  {ps : List HxsThreadPatchModel} {m : Mem 64} (hm : (P ⋆ R) m)
  (hR : ∀ mR, R mR → HxsPatchArrayRoAt p ps mR) : HxsPatchArrayRoAt p ps m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨hlen, hall⟩
  refine ⟨hlen, fun q hq => ?_⟩
  rcases hall q hq with ⟨hl, a1, a2, a3, a4, a5, hpts, ⟨b1, b2, b3, b4, b5, b6, b7,
    lb0, lb1, lb2, lb3, lb4, lb5, lb6⟩, lq, lzs, lzm, lzx, lpc⟩
  refine ⟨hl, a1, a2, a3, a4, a5, fun k hk => ?_,
    ⟨b1, b2, b3, b4, b5, b6, b7, loadVal_frame hEq lb0, loadVal_frame hEq lb1,
      loadVal_frame hEq lb2, loadVal_frame hEq lb3, loadVal_frame hEq lb4,
      loadVal_frame hEq lb5, loadVal_frame hEq lb6⟩,
    loadVal_frame hEq lq, loadVal_frame hEq lzs, loadVal_frame hEq lzm,
    loadVal_frame hEq lzx, loadVal_frame hEq lpc⟩
  rcases hpts k hk with ⟨c1, c2, c3, c4, lc0, lc1, lc2, lc3⟩
  exact ⟨c1, c2, c3, c4, loadVal_frame hEq lc0, loadVal_frame hEq lc1,
    loadVal_frame hEq lc2, loadVal_frame hEq lc3⟩

private theorem hxs_word64Slots_unpack10 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
  (h : (HxsWord64Slots p 10 ⋆ R) m) :
  ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 64,
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
      cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
      cell64 (p + 72#64) w9 ⋆ R) m := by
  rw [show (10 : Nat) = 6 + 4 from rfl, hxs_word64Slots_split,
    show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl] at h
  obtain ⟨w0, w1, w2, w3, w4, w5, h1⟩ := hxs_word64Slots_unpack6
    (fperm% h : (HxsWord64Slots p 6 ⋆ _) m)
  obtain ⟨w6, w7, w8, w9, h2⟩ := hxs_word64Slots_unpack4
    (fperm% h1 : (HxsWord64Slots (p + 48#64) 4 ⋆ _) m)
  simp only [BitVec.add_assoc,
    show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl,
    show (48#64 : BitVec 64) + 16#64 = 64#64 from rfl,
    show (48#64 : BitVec 64) + 24#64 = 72#64 from rfl] at h2
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, by fperm h2⟩

/-! ## 2. **[EXPORT 3]** `brep_hxs_sweep_thread_patch` -/

private theorem hxs_patch60_split (p : BitVec 64) :
  HxsWord64Slots p 60 =
    (HxsWord64Slots p 4 ⋆ HxsWord64Slots (p + 32#64) 4 ⋆ HxsWord64Slots (p + 64#64) 4 ⋆
      HxsWord64Slots (p + 96#64) 4 ⋆ HxsWord64Slots (p + 128#64) 4 ⋆ HxsWord64Slots (p + 160#64) 4 ⋆
      HxsWord64Slots (p + 192#64) 4 ⋆ HxsWord64Slots (p + 224#64) 4 ⋆
        HxsWord64Slots (p + 256#64) 4 ⋆
      HxsWord64Slots (p + 288#64) 4 ⋆ HxsWord64Slots (p + 320#64) 4 ⋆
        HxsWord64Slots (p + 352#64) 4 ⋆
      HxsWord64Slots (p + 384#64) 6 ⋆ HxsWord64Slots (p + 432#64) 6) := by
  have hS : ∀ (b : BitVec 64) (a c : Nat), HxsWord64Slots b (a + c) =
    (HxsWord64Slots b a ⋆ HxsWord64Slots (b + BitVec.ofNat 64 (8 * a)) c) := hxs_word64Slots_split
  rw [show (60 : Nat) =
    4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (6 + 6)))))))))))) from rfl]
  simp only [hS, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl,
    show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl, BitVec.add_assoc]
  have h1 : (32#64 : BitVec 64) + 32#64 = 64#64 := rfl
  have h2 : (32#64 : BitVec 64) + 64#64 = 96#64 := rfl
  have h3 : (32#64 : BitVec 64) + 96#64 = 128#64 := rfl
  have h4 : (32#64 : BitVec 64) + 128#64 = 160#64 := rfl
  have h5 : (32#64 : BitVec 64) + 160#64 = 192#64 := rfl
  have h6 : (32#64 : BitVec 64) + 192#64 = 224#64 := rfl
  have h7 : (32#64 : BitVec 64) + 224#64 = 256#64 := rfl
  have h8 : (32#64 : BitVec 64) + 256#64 = 288#64 := rfl
  have h9 : (32#64 : BitVec 64) + 288#64 = 320#64 := rfl
  have h10 : (32#64 : BitVec 64) + 320#64 = 352#64 := rfl
  have h11 : (32#64 : BitVec 64) + 352#64 = 384#64 := rfl
  have h12 : (32#64 : BitVec 64) + (32#64 + (32#64 + (32#64 + (32#64 + (32#64 + (32#64 +
    (32#64 + (32#64 + (32#64 + (32#64 + (32#64 + 48#64))))))))))) = 432#64 := rfl
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem hxs_prof_norm_inI64 {s : HxsSpecModel} (hs : HxsSpecValid s)
  {pr : HxsProfileModel} (hpr : HxsProfileValid s pr) :
  let np := hxsNormProfile pr
  HxsProfPtValid s np.1.1 np.1.2.1 np.1.2.2 ∧
  HxsProfPtValid s np.2.1.1 np.2.1.2.1 np.2.1.2.2 ∧
  HxsProfPtValid s np.2.2.1 np.2.2.2.1 np.2.2.2.2 ∧
  hxsInI64 np.1.1 ∧ hxsInI64 np.1.2.1 ∧ hxsInI64 np.1.2.2 ∧
  hxsInI64 np.2.1.1 ∧ hxsInI64 np.2.1.2.1 ∧ hxsInI64 np.2.1.2.2 ∧
  hxsInI64 np.2.2.1 ∧ hxsInI64 np.2.2.2.1 ∧ hxsInI64 np.2.2.2.2 ∧
  hxsInI64 (np.1.2.1 * hxsWpMul12 np.1.2.2) ∧
  hxsInI64 (np.2.1.2.1 * hxsWpMul12 np.2.1.2.2) ∧
  hxsInI64 (np.2.2.2.1 * hxsWpMul12 np.2.2.2.2) := by
  have hPtIn : ∀ wr wz wp, HxsProfPtValid s wr wz wp →
    hxsInI64 wr ∧ hxsInI64 wz ∧ hxsInI64 wp ∧ hxsInI64 (wz * hxsWpMul12 wp) := by
    intro wr wz wp ⟨hwp, hlo, hhi, hz0, hz1⟩
    have hwpB : (1 : Int) ≤ wp ∧ wp ≤ 6 := by rcases hwp with rfl | rfl | rfl | rfl | rfl <;> omega
    have hmB : (1 : Int) ≤ hxsWpMul12 wp ∧ hxsWpMul12 wp ≤ 12 := by
      rcases hwp with rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hs with ⟨_, hr1, hr2, _, _, _, _, _, hrm1, hrm2, hrx1, hrx2, _, hzh1, hzh2, _⟩
    have hrB1 := hxs_in_range_prod (a := s.radius - s.profileRMin) (b := wp) (A := 32768) (B := 6)
      (by omega) (by omega)
    have hrB2 := hxs_in_range_prod (a := s.radius + s.profileRMax) (b := wp) (A := 32768) (B := 6)
      (by omega) (by omega)
    have hzB := hxs_in_range_prod (a := s.profileZHeight) (b := wp) (A := 16384) (B := 6)
      (by omega) (by omega)
    have hzm := hxs_in_range_prod (a := wz) (b := hxsWpMul12 wp) (A := 98304) (B := 12)
      (by omega) (by omega)
    exact ⟨by unfold hxsInI64; omega, by unfold hxsInI64; omega, by unfold hxsInI64; omega,
      hxs_in64_of_bound hzm (by decide)⟩
  rcases hpr with ⟨hk, hwp0, hwp2, hv0, hv2⟩ | ⟨hk, hv0, hv1, hv2⟩
  · have hnv0 : HxsProfPtValid s (2 * pr.wr0) (2 * pr.wz0) 2 := by
      rcases hv0 with ⟨_, h1, h2, h3, h4⟩
      exact ⟨Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega⟩
    have hnv1 : HxsProfPtValid s (pr.wr0 + pr.wr2) (pr.wz0 + pr.wz2) 2 := by
      rcases hv0 with ⟨_, h1, h2, h3, h4⟩; rcases hv2 with ⟨_, g1, g2, g3, g4⟩
      exact ⟨Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega⟩
    have hnv2 : HxsProfPtValid s (2 * pr.wr2) (2 * pr.wz2) 2 := by
      rcases hv2 with ⟨_, h1, h2, h3, h4⟩
      exact ⟨Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega⟩
    have i0 := hPtIn _ _ _ hnv0; have i1 := hPtIn _ _ _ hnv1; have i2 := hPtIn _ _ _ hnv2
    dsimp only [hxsNormProfile]; simp only [hk, beq_self_eq_true, ↓reduceIte]
    exact ⟨hnv0, hnv1, hnv2, i0.1, i0.2.1, i0.2.2.1, i1.1, i1.2.1, i1.2.2.1,
      i2.1, i2.2.1, i2.2.2.1, i0.2.2.2, i1.2.2.2, i2.2.2.2⟩
  · have i0 := hPtIn _ _ _ hv0; have i1 := hPtIn _ _ _ hv1; have i2 := hPtIn _ _ _ hv2
    have hne : (pr.profileKind == 0) = false := by simp [hk]
    dsimp only [hxsNormProfile]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hv0, hv1, hv2, i0.1, i0.2.1, i0.2.2.1, i1.1, i1.2.1, i1.2.2.1,
      i2.1, i2.2.1, i2.2.2.1, i0.2.2.2, i1.2.2.2, i2.2.2.2⟩

private theorem hxs_boxStep_with_sd (b : HxsBox3Model) (pt : HxsCtrlPtModel) (mul sd : Int) :
  { hxsBoxStep b pt mul with scaleDen := sd } = hxsBoxStep { b with scaleDen := sd } pt mul := rfl

private theorem hxs_boxInit_with_sd (pt : HxsCtrlPtModel) (mul sd1 sd2 : Int) :
  { hxsBoxInit pt mul sd1 with scaleDen := sd2 } = hxsBoxInit pt mul sd2 := rfl

private theorem hxs_sweepThreadPatch_aabb_eq (s : HxsSpecModel) (q : Nat) (pr : HxsProfileModel) :
  (hxsSweepThreadPatch s q pr).aabb =
    let np := hxsNormProfile pr
    { (hxsBoxAfterCol s q np.2.2.1 np.2.2.2.1 np.2.2.2.2 false
      (hxsBoxAfterCol s q np.2.1.1 np.2.1.2.1 np.2.1.2.2 false
        (hxsBoxAfterCol s q np.1.1 np.1.2.1 np.1.2.2 true
          { xmin := 0, xmax := 0, ymin := 0, ymax := 0,
            zmin := 0, zmax := 0, scaleDen := 1 }))) with
      scaleDen := 576 * s.frame.frameScale } := by
  dsimp only [hxsSweepThreadPatch, hxsBoxOfScaledPts, hxsBoxAfterCol, List.foldl]
  simp only [↓reduceIte, Bool.false_eq_true, hxs_boxStep_with_sd, hxs_boxInit_with_sd]

private theorem hxs_sweep_out_pack {outPtr : BitVec 64} {s : HxsSpecModel} {q : Nat}
  {pr : HxsProfileModel} {R : Mem 64 → Prop} {mEnd : Mem 64}
  (hOk : HxsSpecValid s) (hPrOk : HxsProfileValid s pr) (hqLt : (q : Int) < s.nQuarters)
  (hmEnd :
    (let np := hxsNormProfile pr
      let z0 := np.1.2.1 * hxsWpMul12 np.1.2.2
      let z1 := np.2.1.2.1 * hxsWpMul12 np.2.1.2.2
      let z2 := np.2.2.2.1 * hxsWpMul12 np.2.2.2.2
      let zmn := min (min z0 z1) z2
      let zmx := max (max z0 z1) z2
      let b0 := hxsBoxAfterCol s q np.1.1 np.1.2.1 np.1.2.2 true
        { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0, scaleDen := 1 }
      let b1 := hxsBoxAfterCol s q np.2.1.1 np.2.1.2.1 np.2.1.2.2 false b0
      let b2 := hxsBoxAfterCol s q np.2.2.1 np.2.2.2.1 np.2.2.2.2 false b1
      HxsBox3BoundsAt (outPtr + 384#64) b2 ⋆
      cell64 (outPtr + 432#64) (BitVec.ofInt 64 (576 * s.frame.frameScale)) ⋆
      HxsColWrittenAt outPtr 0 s q np.1.1 np.1.2.1 np.1.2.2 ⋆
      HxsColWrittenAt outPtr 1 s q np.2.1.1 np.2.1.2.1 np.2.1.2.2 ⋆
      HxsColWrittenAt outPtr 2 s q np.2.2.1 np.2.2.2.1 np.2.2.2.2 ⋆
      cell64 (outPtr + 440#64) (BitVec.ofInt 64 (q : Int)) ⋆
      cell64 (outPtr + 448#64) (BitVec.ofInt 64 (4 * zmn + 12 * (q : Int) * s.pitch)) ⋆
      cell64 (outPtr + 456#64) (BitVec.ofInt 64 (4 * zmn + 12 * (q : Int) * s.pitch)) ⋆
      cell64 (outPtr + 464#64) (BitVec.ofInt 64 (4 * zmx + 12 * ((q : Int) + 1) * s.pitch)) ⋆
      cell64 (outPtr + 472#64) (BitVec.ofInt 64 (48 * s.pitch - 4 * (zmx - zmn))) ⋆ R) mEnd) :
  (HxsThreadPatchAt outPtr (hxsSweepThreadPatch s q pr) ⋆ R) mEnd := by
  have hNorm := hxs_prof_norm_inI64 hOk hPrOk
  let np := hxsNormProfile pr
  let z0 := np.1.2.1 * hxsWpMul12 np.1.2.2
  let z1 := np.2.1.2.1 * hxsWpMul12 np.2.1.2.2
  let z2 := np.2.2.2.1 * hxsWpMul12 np.2.2.2.2
  let zmn := min (min z0 z1) z2
  let zmx := max (max z0 z1) z2
  have hBoxEq := hxs_sweepThreadPatch_aabb_eq s q pr
  have hSdIn : hxsInI64 (576 * s.frame.frameScale) := by
    have := hOk.1.1; have := hOk.1.2.1; unfold hxsInI64; omega
  have hB0 : ((HxsBox3BoundsAt (outPtr + 384#64) (hxsSweepThreadPatch s q pr).aabb ⋆
    cell64 (outPtr + 384#64 + 48#64) (BitVec.ofInt 64 (576 * s.frame.frameScale))) ⋆
    (HxsColWrittenAt outPtr 0 s q np.1.1 np.1.2.1 np.1.2.2 ⋆
      HxsColWrittenAt outPtr 1 s q np.2.1.1 np.2.1.2.1 np.2.1.2.2 ⋆
      HxsColWrittenAt outPtr 2 s q np.2.2.1 np.2.2.2.1 np.2.2.2.2 ⋆
      cell64 (outPtr + 440#64) (BitVec.ofInt 64 (q : Int)) ⋆
      cell64 (outPtr + 448#64) (BitVec.ofInt 64 (4 * zmn + 12 * (q : Int) * s.pitch)) ⋆
      cell64 (outPtr + 456#64) (BitVec.ofInt 64 (4 * zmn + 12 * (q : Int) * s.pitch)) ⋆
      cell64 (outPtr + 464#64) (BitVec.ofInt 64 (4 * zmx + 12 * ((q : Int) + 1) * s.pitch)) ⋆
      cell64 (outPtr + 472#64) (BitVec.ofInt 64 (48 * s.pitch - 4 * (zmx - zmn))) ⋆ R)) mEnd := by
    rw [show outPtr + 384#64 + 48#64 = outPtr + 432#64 by rw [BitVec.add_assoc]; rfl, hBoxEq]
    fperm [HxsBox3BoundsAt] hmEnd
  have hBoxAt : (HxsBox3At (outPtr + 384#64) (hxsSweepThreadPatch s q pr).aabb ⋆ _) mEnd :=
    hxs_sep_weaken_l hB0 fun m0 hm0 => ⟨hSdIn, hm0⟩
  have hFinal : ((HxsArrayAt 32 HxsCtrlPtAt outPtr (hxsSweepThreadPatch s q pr).pts ⋆
    HxsBox3At (outPtr + 384#64) (hxsSweepThreadPatch s q pr).aabb ⋆
    cell64 (outPtr + 440#64) (BitVec.ofInt 64 (hxsSweepThreadPatch s q pr).quarterIdx) ⋆
    cell64 (outPtr + 448#64) (BitVec.ofInt 64 (hxsSweepThreadPatch s q pr).zStart48) ⋆
    cell64 (outPtr + 456#64) (BitVec.ofInt 64 (hxsSweepThreadPatch s q pr).zMin48) ⋆
    cell64 (outPtr + 464#64) (BitVec.ofInt 64 (hxsSweepThreadPatch s q pr).zMax48) ⋆
    cell64 (outPtr + 472#64) (BitVec.ofInt 64 (hxsSweepThreadPatch s q pr).pitchClearance48)) ⋆
    R) mEnd := by
    simp only [np, hxsSweepThreadPatch, HxsArrayAt, HxsColWrittenAt, BitVec.add_assoc,
      show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero,
      show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl,
      show (64#64 : BitVec 64) + 32#64 = 96#64 from rfl,
      show (96#64 : BitVec 64) + 32#64 = 128#64 from rfl,
      show (128#64 : BitVec 64) + 32#64 = 160#64 from rfl,
      show (160#64 : BitVec 64) + 32#64 = 192#64 from rfl,
      show (192#64 : BitVec 64) + 32#64 = 224#64 from rfl,
      show (224#64 : BitVec 64) + 32#64 = 256#64 from rfl,
      show (256#64 : BitVec 64) + 32#64 = 288#64 from rfl,
      show (288#64 : BitVec 64) + 32#64 = 320#64 from rfl,
      show (320#64 : BitVec 64) + 32#64 = 352#64 from rfl] at hBoxAt ⊢
    fperm hBoxAt
  refine hxs_sep_weaken_l hFinal fun m0 hm0 => ?_
  rcases hOk with ⟨_, _, _, hp1, hp2, hnq1, hnq2, _, _, _, _, _, _, hzh1, hzh2, hzhp⟩
  have hZB : ∀ (wr wz wp : Int), HxsProfPtValid s wr wz wp →
    0 ≤ wz * hxsWpMul12 wp ∧ wz * hxsWpMul12 wp ≤ 196608 := by
    intro wr wz wp ⟨hwp, _, _, hz0, hz1⟩
    have hm : 1 ≤ hxsWpMul12 wp ∧ hxsWpMul12 wp ≤ 12 := by
      rcases hwp with h | h | h | h | h <;> (rw [h]; decide)
    have hwp12 : wp * hxsWpMul12 wp = 12 := by
      rcases hwp with h | h | h | h | h <;> (rw [h]; decide)
    have hge0 := Int.mul_nonneg hz0 (by omega : 0 ≤ hxsWpMul12 wp)
    have hle := Int.mul_le_mul_of_nonneg_right hz1 (by omega : 0 ≤ hxsWpMul12 wp)
    have : s.profileZHeight * wp * hxsWpMul12 wp = 12 * s.profileZHeight := by
      rw [Int.mul_assoc, hwp12, Int.mul_comm]
    omega
  have hzB0 : 0 ≤ z0 ∧ z0 ≤ 196608 := hZB _ _ _ hNorm.1
  have hzB1 : 0 ≤ z1 ∧ z1 ≤ 196608 := hZB _ _ _ hNorm.2.1
  have hzB2 : 0 ≤ z2 ∧ z2 ≤ 196608 := hZB _ _ _ hNorm.2.2.1
  have h01mn : 0 ≤ min z0 z1 ∧ min z0 z1 ≤ 196608 := by dsimp [min]; split <;> omega
  have hzmnB : 0 ≤ zmn ∧ zmn ≤ 196608 := by dsimp [zmn, min]; split <;> omega
  have h01mx : 0 ≤ max z0 z1 ∧ max z0 z1 ≤ 196608 := by dsimp [max]; split <;> omega
  have hzmxB : 0 ≤ zmx ∧ zmx ≤ 196608 := by dsimp [zmx, max]; split <;> omega
  have hqpB := hxs_in_range_prod (a := (q : Int)) (b := s.pitch)
    (A := 128) (B := 16384) (by omega) (by omega)
  have hq1pB := hxs_in_range_prod (a := (q : Int) + 1) (b := s.pitch)
    (A := 129) (B := 16384) (by omega) (by omega)
  have hq12 : 12 * (q : Int) * s.pitch = 12 * ((q : Int) * s.pitch) := Int.mul_assoc _ _ _
  have hq12b : 12 * ((q : Int) + 1) * s.pitch = 12 * (((q : Int) + 1) * s.pitch) :=
    Int.mul_assoc _ _ _
  exact ⟨rfl,
    by change hxsInI64 (q : Int); unfold hxsInI64; omega,
    by change hxsInI64 (4 * zmn + 12 * (q : Int) * s.pitch); unfold hxsInI64; rw [hq12]; omega,
    by change hxsInI64 (4 * zmn + 12 * (q : Int) * s.pitch); unfold hxsInI64; rw [hq12]; omega,
    by
      change hxsInI64 (4 * zmx + 12 * ((q : Int) + 1) * s.pitch)
      unfold hxsInI64; rw [hq12b]; omega,
    by change hxsInI64 (48 * s.pitch - 4 * (zmx - zmn)); unfold hxsInI64; omega,
    hm0⟩

private theorem hxs_sweep_seed_col {outPtr : BitVec 64} {j : Nat} {wr wz wp : Int}
  {w2 : BitVec 64} {B R : Mem 64 → Prop} {m : Mem 64}
  (hwr : hxsInI64 wr) (hwz : hxsInI64 wz) (hwp : hxsInI64 wp)
  (hm : (cell64 (outPtr + BitVec.ofNat 64 (32 * j)) (BitVec.ofInt 64 wr) ⋆
    cell64 (outPtr + BitVec.ofNat 64 (32 * j) + 8#64) (BitVec.ofInt 64 wz) ⋆
    cell64 (outPtr + BitVec.ofNat 64 (32 * j) + 16#64) w2 ⋆
    cell64 (outPtr + BitVec.ofNat 64 (32 * j) + 24#64) (BitVec.ofInt 64 wp) ⋆
    HxsWord64Slots (outPtr + BitVec.ofNat 64 (32 * (3 + j))) 4 ⋆
    HxsWord64Slots (outPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
    HxsWord64Slots (outPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆ B ⋆ R) m) :
  ((HxsColSlotsAt outPtr j wr wz wp ⋆ B) ⋆ R) m := by
  have hW : ((fun mx => ∃ w, cell64 (outPtr + BitVec.ofNat 64 (32 * j) + 16#64) w mx) ⋆ _) m :=
    hxs_sep_weaken_l (fperm% hm : (cell64 (outPtr + BitVec.ofNat 64 (32 * j) + 16#64) _ ⋆ _) m)
      fun _ c => ⟨w2, c⟩
  have hA : (((cell64 (outPtr + BitVec.ofNat 64 (32 * j)) (BitVec.ofInt 64 wr) ⋆
    cell64 (outPtr + BitVec.ofNat 64 (32 * j) + 8#64) (BitVec.ofInt 64 wz) ⋆
    (fun mx => ∃ w, cell64 (outPtr + BitVec.ofNat 64 (32 * j) + 16#64) w mx) ⋆
    cell64 (outPtr + BitVec.ofNat 64 (32 * j) + 24#64) (BitVec.ofInt 64 wp)) ⋆
    HxsWord64Slots (outPtr + BitVec.ofNat 64 (32 * (3 + j))) 4 ⋆
    HxsWord64Slots (outPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
    HxsWord64Slots (outPtr + BitVec.ofNat 64 (32 * (9 + j))) 4) ⋆ (B ⋆ R)) m := by fperm hW
  have hCS := hxs_sep_weaken_l hA fun m0 hm0 =>
    show HxsColSlotsAt outPtr j wr wz wp m0 from ⟨hwr, hwz, hwp, hm0⟩
  fperm hCS

private theorem hxs_sweep_zmin_if_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
  {m : Mem 64} {a b : Int} {k : Tup Val [i64] → Expr Val Cont rs}
  (haR : hxsInI64 a) (hbR : hxsInI64 b)
  (hK : wp Γ Q X (k (BitVec.ofInt 64 (min a b), PUnit.unit)) m) :
  wp Γ Q X
    (Expr.group (fun _ => Blocks.cons k Blocks.nil)
      (fun Js =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
          args := (Arg.var (BitVec.ofInt 64 b), Arg.var (BitVec.ofInt 64 a), PUnit.unit) }
          fun c =>
        Expr.jnz (Arg.var c.fst)
          (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 b), PUnit.unit))
          (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 a), PUnit.unit)))) m := by
  apply wp_join_state (α := Unit) (proj := fun _ => (BitVec.ofInt 64 (min a b), PUnit.unit))
    (Inv := fun _ ml => m = ml)
  · rintro _ _ _ rfl; exact hK
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hlt := (hxs_bv64_slt_iff hbR haR).mp hc
        have hJ' := hJ () m rfl; rw [Int.min_eq_right (by omega)] at hJ'; exact hJ'
      · ftactic =>
        have hge := (hxs_bv64_slt_false_iff hbR haR).mp hc
        have hJ' := hJ () m rfl; rw [Int.min_eq_left (by omega)] at hJ'; exact hJ'

private theorem hxs_sweep_zmax_if_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
  {m : Mem 64} {a b : Int} {k : Tup Val [i64] → Expr Val Cont rs}
  (haR : hxsInI64 a) (hbR : hxsInI64 b)
  (hK : wp Γ Q X (k (BitVec.ofInt 64 (max a b), PUnit.unit)) m) :
  wp Γ Q X
    (Expr.group (fun _ => Blocks.cons k Blocks.nil)
      (fun Js =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
          args := (Arg.var (BitVec.ofInt 64 b), Arg.var (BitVec.ofInt 64 a), PUnit.unit) }
          fun c =>
        Expr.jnz (Arg.var c.fst)
          (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 b), PUnit.unit))
          (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 a), PUnit.unit)))) m := by
  apply wp_join_state (α := Unit) (proj := fun _ => (BitVec.ofInt 64 (max a b), PUnit.unit))
    (Inv := fun _ ml => m = ml)
  · rintro _ _ _ rfl; exact hK
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hgt := (hxs_bv64_slt_iff haR hbR).mp hc
        have hJ' := hJ () m rfl; rw [Int.max_eq_right (by omega)] at hJ'; exact hJ'
      · ftactic =>
        have hle := (hxs_bv64_slt_false_iff haR hbR).mp hc
        have hJ' := hJ () m rfl; rw [Int.max_eq_left (by omega)] at hJ'; exact hJ'

/-- 11. **[EXPORT 3]** `brep_hxs_sweep_thread_patch`: exact degree-`(3, 2)` helical thread /
coil-spring surface patch generator with tight convex-hull 3D AABB & pitch-clearance cert. -/
public theorem hxs_sweep_thread_patch_wp (Γ : Env)
  (hSpecV : Γ.Has "brep_hxs_spec_valid" hxsSpecValidSpec)
  (hChkPt : Γ.Has "brep_hxs_check_prof_pt" hxsCheckProfPtSpec)
  (hCol : Γ.Has "brep_hxs_sweep_col" hxsSweepColSpec)
  (hWpMul : Γ.Has "brep_hxs_wp_mul12" hxsWpMul12Spec) :
  ∀ xs m Q X, hxsSweepThreadPatchSpec xs m Q X →
    Func.wp Γ brep_hxs_sweep_thread_patch.body xs m Q X := by
  dsimp only [brep_hxs_sweep_thread_patch, hxsSweepThreadPatchSpec]
  rintro ⟨sPtr, qBv, prPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨s, pr, R, hSNe, hPNe, hONe, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_hxs_sweep_thread_patch_body]
    rcases hNull with rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  · dsimp only at hSNe hPNe hONe hMem hRo hQ
    have hHold : HxsHoldPost (∀ rc m',
      (rc = 1#64 ↔ (HxsSpecValid s ∧ (qBv.toNat : Int) < s.nQuarters ∧ HxsProfileValid s pr)) →
      (rc = 1#64 → (HxsThreadPatchAt outPtr (hxsSweepThreadPatch s qBv.toNat pr) ⋆ R) m') →
      (rc ≠ 1#64 → (HxsWord64Slots outPtr 60 ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : HxsHoldPost (¬ (HxsSpecValid s ∧ (qBv.toNat : Int) < s.nQuarters ∧
      HxsProfileValid s pr) → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (hxs_fail3_iff hN)
        (fun h => absurd h (by decide)) (fun _ => hMem)⟩
    have hSpecM := hxs_frame_spec hMem (fun mR hr => (hRo mR hr).1)
    have hProfM := hxs_frame_profile_main hMem (fun mR hr => (hRo mR hr).2)
    dsimp only [Func.wp, brep_hxs_sweep_thread_patch_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSpecV
        dsimp only [vals, Arg.val, hxsSpecValidSpec]
        right; refine ⟨s, hSNe, hSpecM, fun rc hIff => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
            exact hF3.val fun h => hc (hIff.mpr h.1)
          · ftactic =>
            have hOk : HxsSpecValid s := hIff.mp hc
            clear hc hIff
            sym =>
              fsteps_nogrp; ftactic => apply hxs_wp_load64 hSpecM.2.2.2.2.2.2.2.2.2.2.1
              fsteps_nogrp
              · ftactic =>
                have hnqPos : 0 ≤ s.nQuarters ∧ s.nQuarters ≤ 128 := by
                 rcases hOk with ⟨_, _, _, _, _, h1, h2, _⟩; omega
                have heq : (s.nQuarters.toNat : Int) = s.nQuarters :=
                 Int.toNat_of_nonneg hnqPos.1
                have hnqToNat : (BitVec.ofInt 64 s.nQuarters).toNat = s.nQuarters.toNat := by
                 conv => lhs; arg 1; rw [← heq]
                 rw [hxs_bv64_ofInt_ofNat, hxs_bv64_ofNat_toNat (by omega)]
                rw [hnqToNat] at hc
                exact hF3.val fun h => by
                 have hlt : (qBv.toNat : Int) < s.nQuarters := h.2.1
                 have hge : s.nQuarters.toNat ≤ qBv.toNat := by omega
                 omega
              · ftactic =>
                have hnqPos : 0 ≤ s.nQuarters ∧ s.nQuarters ≤ 128 := by
                 rcases hOk with ⟨_, _, _, _, _, h1, h2, _⟩; omega
                have heq : (s.nQuarters.toNat : Int) = s.nQuarters :=
                 Int.toNat_of_nonneg hnqPos.1
                have hnqToNat : (BitVec.ofInt 64 s.nQuarters).toNat = s.nQuarters.toNat := by
                 conv => lhs; arg 1; rw [← heq]
                 rw [hxs_bv64_ofInt_ofNat, hxs_bv64_ofNat_toNat (by omega)]
                rw [hnqToNat] at hc
                have hqLt : (qBv.toNat : Int) < s.nQuarters := by rw [← heq]; omega
                let q := qBv.toNat
                have hqEq : qBv = BitVec.ofNat 64 q :=
                 BitVec.eq_of_toNat_eq (by rw [hxs_bv64_ofNat_toNat qBv.isLt])
                rcases hProfM with ⟨hk64, hwr0R, hwz0R, hwp0R, hwr1R, hwz1R, hwp1R,
                 hwr2R, hwz2R, hwp2R, lk, lwr0, lwz0, lwp0, lwr1, lwz1, lwp1, lwr2, lwz2, lwp2⟩
                sym =>
                 fsteps_nogrp; ftactic => apply hxs_wp_load64 lk
                 fsteps_nogrp
                 ftactic =>
                  let np := hxsNormProfile pr
                  apply wp_join_state (α := Unit)
                   (proj := fun _ =>
                    (BitVec.ofInt 64 np.1.1, BitVec.ofInt 64 np.1.2.1,
                     BitVec.ofInt 64 np.1.2.2, BitVec.ofInt 64 np.2.1.1,
                     BitVec.ofInt 64 np.2.1.2.1, BitVec.ofInt 64 np.2.1.2.2,
                     BitVec.ofInt 64 np.2.2.1, BitVec.ofInt 64 np.2.2.2.1,
                     BitVec.ofInt 64 np.2.2.2.2, ()))
                   (Inv := fun _ ml => m = ml ∧ HxsProfileValid s pr)
                  · rintro _ _ _ ⟨rfl, hPrOk⟩
                    simp only [Blocks.get]
                    have hNorm := hxs_prof_norm_inI64 hOk hPrOk
                    rw [hxs_patch60_split] at hMem
                    obtain ⟨w00, w01, w02, w03, hS0⟩ := hxs_word64Slots_unpack4
                     (fperm% hMem : (HxsWord64Slots outPtr 4 ⋆ _) m)
                    -- Seed col 0 & sweep col 0
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      rename_i mS0 hmS0
                      apply wp_call_of_spec; apply hCol
                      dsimp only [vals, Arg.val, hxsSweepColSpec]
                      let R0 : Mem 64 → Prop :=
                       HxsWord64Slots (outPtr + 32#64) 4 ⋆
                       HxsWord64Slots (outPtr + 64#64) 4 ⋆
                       HxsWord64Slots (outPtr + 128#64) 4 ⋆
                       HxsWord64Slots (outPtr + 160#64) 4 ⋆
                       HxsWord64Slots (outPtr + 224#64) 4 ⋆
                       HxsWord64Slots (outPtr + 256#64) 4 ⋆
                       HxsWord64Slots (outPtr + 320#64) 4 ⋆
                       HxsWord64Slots (outPtr + 352#64) 4 ⋆
                       HxsWord64Slots (outPtr + 432#64) 6 ⋆ R
                      refine ⟨s, q, 0, np.1.1, np.1.2.1, np.1.2.2, R0, hqEq, rfl, hOk, hqLt,
                       by omega, hNorm.1,
                       fun mR hmR => by
                        dsimp only [R0] at hmR
                        exact hxs_frame_spec (fperm% hmR : (_ ⋆ R) mR) (fun m0 hr => (hRo m0 hr).1),
                       Or.inl ⟨rfl, ?_, fun mC0 hC0 => ?_⟩⟩
                      · exact hxs_sweep_seed_col hNorm.2.2.2.1 hNorm.2.2.2.2.1
                          hNorm.2.2.2.2.2.1 (by
                            dsimp only [R0]
                            simp only [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl,
                              BitVec.add_zero]
                            fperm hmS0)
                      · obtain ⟨w10, w11, w12, w13, hS1⟩ := hxs_word64Slots_unpack4
                          (fperm% hC0 : (HxsWord64Slots (outPtr + 32#64) 4 ⋆ _) mC0)
                        sym =>
                         fsteps_nogrp
                         ftactic =>
                          rename_i mS1 hmS1
                          apply wp_call_of_spec; apply hCol
                          dsimp only [vals, Arg.val, hxsSweepColSpec]
                          let R1 : Mem 64 → Prop :=
                           HxsColWrittenAt outPtr 0 s q np.1.1 np.1.2.1 np.1.2.2 ⋆
                           HxsWord64Slots (outPtr + 64#64) 4 ⋆
                           HxsWord64Slots (outPtr + 160#64) 4 ⋆
                           HxsWord64Slots (outPtr + 256#64) 4 ⋆
                           HxsWord64Slots (outPtr + 352#64) 4 ⋆
                           HxsWord64Slots (outPtr + 432#64) 6 ⋆ R
                          let b0 : HxsBox3Model :=
                           hxsBoxAfterCol s q np.1.1 np.1.2.1 np.1.2.2 true
                            { xmin := 0, xmax := 0, ymin := 0, ymax := 0,
                              zmin := 0, zmax := 0, scaleDen := 1 }
                          refine ⟨s, q, 1, np.2.1.1, np.2.1.2.1, np.2.1.2.2, R1, hqEq, rfl,
                           hOk, hqLt, by omega, hNorm.2.1,
                           fun mR hmR => by
                            dsimp only [R1] at hmR
                            exact hxs_frame_spec (fperm% hmR : (_ ⋆ R) mR) (fun m0 hr =>
                             (hRo m0 hr).1),
                           Or.inr ⟨b0, Or.inl rfl, ?_, fun mC1 hC1 => ?_⟩⟩
                          · exact hxs_sweep_seed_col hNorm.2.2.2.2.2.2.1
                              hNorm.2.2.2.2.2.2.2.1 hNorm.2.2.2.2.2.2.2.2.1
                              (by
                                rw [show outPtr + 32#64 + 8#64 = outPtr + 40#64 by
                                  rw [BitVec.add_assoc]; rfl,
                                  show outPtr + 32#64 + 24#64 = outPtr + 56#64 by
                                    rw [BitVec.add_assoc]; rfl] at hmS1
                                dsimp only [R1]
                                rw [show outPtr + BitVec.ofNat 64 (32 * 1) + 8#64 =
                                  outPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
                                  show outPtr + BitVec.ofNat 64 (32 * 1) + 24#64 =
                                    outPtr + 56#64 by rw [BitVec.add_assoc]; rfl]
                                fperm hmS1)
                          · obtain ⟨w20, w21, w22, w23, hS2⟩ := hxs_word64Slots_unpack4
                              (fperm% hC1 : (HxsWord64Slots (outPtr + 64#64) 4 ⋆ _) mC1)
                            sym =>
                             fsteps_nogrp
                             ftactic =>
                              rename_i mS2 hmS2
                              apply wp_call_of_spec; apply hCol
                              dsimp only [vals, Arg.val, hxsSweepColSpec]
                              let R2 : Mem 64 → Prop :=
                               HxsColWrittenAt outPtr 0 s q np.1.1 np.1.2.1 np.1.2.2 ⋆
                               HxsColWrittenAt outPtr 1 s q np.2.1.1 np.2.1.2.1 np.2.1.2.2 ⋆
                               HxsWord64Slots (outPtr + 432#64) 6 ⋆ R
                              let b1 : HxsBox3Model :=
                               hxsBoxAfterCol s q np.2.1.1 np.2.1.2.1 np.2.1.2.2 false b0
                              refine ⟨s, q, 2, np.2.2.1, np.2.2.2.1, np.2.2.2.2, R2,
                               hqEq, rfl, hOk, hqLt, by omega, hNorm.2.2.1,
                               fun mR hmR => by
                                dsimp only [R2] at hmR
                                exact hxs_frame_spec (fperm% hmR : (_ ⋆ R) mR) (fun m0 hr =>
                                 (hRo m0 hr).1),
                               Or.inr ⟨b1, Or.inr rfl, ?_, fun mC2 hC2 => ?_⟩⟩
                              · exact hxs_sweep_seed_col hNorm.2.2.2.2.2.2.2.2.2.1
                                  hNorm.2.2.2.2.2.2.2.2.2.2.1 hNorm.2.2.2.2.2.2.2.2.2.2.2.1
                                  (by
                                    rw [show outPtr + 64#64 + 8#64 = outPtr + 72#64 by
                                      rw [BitVec.add_assoc]; rfl,
                                      show outPtr + 64#64 + 24#64 = outPtr + 88#64 by
                                        rw [BitVec.add_assoc]; rfl] at hmS2
                                    dsimp only [R2]
                                    rw [show outPtr + BitVec.ofNat 64 (32 * 2) + 8#64 =
                                      outPtr + 72#64 by rw [BitVec.add_assoc]; rfl,
                                      show outPtr + BitVec.ofNat 64 (32 * 2) + 24#64 =
                                        outPtr + 88#64 by rw [BitVec.add_assoc]; rfl]
                                    fperm hmS2)
                              · obtain ⟨t0, t1, t2, t3, t4, t5, hTail⟩ :=
                                  hxs_word64Slots_unpack6
                                   (fperm% hC2 : (HxsWord64Slots (outPtr + 432#64) 6 ⋆ _) mC2)
                                have hSp2 := hxs_frame_spec (fperm% hTail : (_ ⋆ R) mC2)
                                 (fun m0 hr => (hRo m0 hr).1)
                                sym =>
                                 fsteps_nogrp
                                 ftactic =>
                                  apply hxs_wp_load64
                                    hSp2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                 fsteps_nogrp
                                 ftactic =>
                                  apply wp_call_of_spec; apply hWpMul
                                  dsimp only [vals, Arg.val, hxsWpMul12Spec]
                                  refine ⟨np.1.2.2, hNorm.2.2.2.2.2.1, rfl, ?_⟩
                                  sym =>
                                   fsteps_nogrp
                                   ftactic =>
                                    apply wp_call_of_spec; apply hWpMul
                                    dsimp only [vals, Arg.val, hxsWpMul12Spec]
                                    refine ⟨np.2.1.2.2, hNorm.2.2.2.2.2.2.2.2.1, rfl, ?_⟩
                                    sym =>
                                     fsteps_nogrp
                                     ftactic =>
                                      apply wp_call_of_spec; apply hWpMul
                                      dsimp only [vals, Arg.val, hxsWpMul12Spec]
                                      refine ⟨np.2.2.2.2, hNorm.2.2.2.2.2.2.2.2.2.2.2.1, rfl, ?_⟩
                                      sym =>
                                       fsteps_nogrp
                                       ftactic =>
                                        rename_i mScl hmScl
                                        let z0 :=
                                         (hxsNormProfile pr).1.2.1 *
                                         hxsWpMul12 (hxsNormProfile pr).1.2.2
                                        let z1 :=
                                         (hxsNormProfile pr).2.1.2.1 *
                                         hxsWpMul12 (hxsNormProfile pr).2.1.2.2
                                        let z2 :=
                                         (hxsNormProfile pr).2.2.2.1 *
                                         hxsWpMul12 (hxsNormProfile pr).2.2.2.2
                                        let zmn := min (min z0 z1) z2
                                        let zmx := max (max z0 z1) z2
                                        have hz0R := hNorm.2.2.2.2.2.2.2.2.2.2.2.2.1
                                        have hz1R := hNorm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                        have hz2R := hNorm.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                        have hmn01R : hxsInI64 (min z0 z1) := by
                                         dsimp [min]; split <;> assumption
                                        have hmx01R : hxsInI64 (max z0 z1) := by
                                         dsimp [max]; split <;> assumption
                                        rw [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_mul,
                                          hxs_bv64_ofInt_mul]
                                        apply hxs_sweep_zmin_if_wp hz0R hz1R
                                        apply hxs_sweep_zmin_if_wp hmn01R hz2R
                                        apply hxs_sweep_zmax_if_wp hz0R hz1R
                                        apply hxs_sweep_zmax_if_wp hmx01R hz2R
                                        have hSpFin := hxs_frame_spec
                                         (fperm% hmScl : (_ ⋆ R) mScl)
                                         (fun m0 hr => (hRo m0 hr).1)
                                        sym =>
                                         fsteps_nogrp
                                         ftactic => apply hxs_wp_load64 hSpFin.2.2.2.2.2.2.2.2.2.1
                                         fsteps_nogrp
                                         ftactic =>
                                          rename_i mEnd hmEnd
                                          rw [show outPtr + 432#64 + 8#64 = outPtr + 440#64 by
                                           rw [BitVec.add_assoc]; rfl,
                                           show outPtr + 432#64 + 16#64 = outPtr + 448#64 by
                                            rw [BitVec.add_assoc]; rfl,
                                           show outPtr + 432#64 + 24#64 = outPtr + 456#64 by
                                            rw [BitVec.add_assoc]; rfl,
                                           show outPtr + 432#64 + 32#64 = outPtr + 464#64 by
                                            rw [BitVec.add_assoc]; rfl,
                                           show outPtr + 432#64 + 40#64 = outPtr + 472#64 by
                                            rw [BitVec.add_assoc]; rfl,
                                           hqEq, ← hxs_bv64_ofInt_ofNat q,
                                           show (576#64 : BitVec 64) = BitVec.ofInt 64 576 from rfl,
                                           show (4#64 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
                                           show (12#64 : BitVec 64) = BitVec.ofInt 64 12 from rfl,
                                           show (48#64 : BitVec 64) = BitVec.ofInt 64 48 from rfl,
                                           show (1#64 : BitVec 64) =
                                             BitVec.ofInt 64 1 from rfl] at hmEnd
                                          simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add,
                                           hxs_bv64_ofInt_sub] at hmEnd
                                          have hOut : (HxsThreadPatchAt outPtr
                                           (hxsSweepThreadPatch s q pr) ⋆ R) mEnd :=
                                           hxs_sweep_out_pack hOk hPrOk hqLt (by fperm hmEnd)
                                          exact hHold.val 1#64 mEnd
                                           ⟨fun _ => ⟨hOk, hqLt, hPrOk⟩, fun _ => rfl⟩
                                           (fun _ => hOut) (fun h => absurd rfl h)
                  · intro Jp hJp
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                       have hk0 : pr.profileKind = 0 := by
                        have := congrArg BitVec.toNat hc
                        rw [hxs_bv64_ofNat_toNat hk64] at this; exact this
                       sym =>
                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwp0
                        fsteps_nogrp
                        · ftactic =>
                          have hne1 : pr.wp0 ≠ 1 := fun h => hc (by rw [h]; rfl)
                          exact hF3.val fun h => by
                           rcases h.2.2 with ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> omega
                        · ftactic =>
                          have hwp0Eq : pr.wp0 = 1 :=
                           (hxs_bv64_ofInt_eq_iff hwp0R (by unfold hxsInI64; omega)).mp hc
                          sym =>
                           fsteps_nogrp; ftactic => apply hxs_wp_load64 lwp2
                           fsteps_nogrp
                           · ftactic =>
                             have hne1 : pr.wp2 ≠ 1 := fun h => hc (by rw [h]; rfl)
                             exact hF3.val fun h => by
                              rcases h.2.2 with ⟨_, _, h2, _⟩ | ⟨h1, _⟩ <;> omega
                           · ftactic =>
                             have hwp2Eq : pr.wp2 = 1 :=
                              (hxs_bv64_ofInt_eq_iff hwp2R (by unfold hxsInI64; omega)).mp hc
                             sym =>
                              fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr0
                              fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz0
                              fsteps_nogrp
                              ftactic =>
                               apply wp_call_of_spec; apply hChkPt
                               dsimp only [vals, Arg.val, hxsCheckProfPtSpec]
                               refine ⟨s, pr.wr0, pr.wz0, 1, hOk, hSpecM,
                                hwr0R, hwz0R, by unfold hxsInI64; omega,
                                rfl, rfl, rfl, fun rc0 hI0 => ?_⟩
                               sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  exact hF3.val fun h => by
                                   rcases h.2.2 with ⟨_, _, _, hv0, _⟩ | ⟨h1, _⟩
                                   · exact hc (hI0.mpr hv0)
                                   · omega
                                · ftactic =>
                                  have hv0 : HxsProfPtValid s pr.wr0 pr.wz0 1 := hI0.mp hc
                                  sym =>
                                   fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr2
                                   fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz2
                                   fsteps_nogrp
                                   ftactic =>
                                    apply wp_call_of_spec; apply hChkPt
                                    dsimp only [vals, Arg.val, hxsCheckProfPtSpec]
                                    refine ⟨s, pr.wr2, pr.wz2, 1, hOk, hSpecM,
                                     hwr2R, hwz2R, by unfold hxsInI64; omega,
                                     rfl, rfl, rfl, fun rc2 hI2 => ?_⟩
                                    sym =>
                                     fsteps_nogrp
                                     · ftactic =>
                                       exact hF3.val fun h => by
                                        rcases h.2.2 with ⟨_, _, _, _, hv2⟩ | ⟨h1, _⟩
                                        · exact hc (hI2.mpr hv2)
                                        · omega
                                     · ftactic =>
                                       have hv2 : HxsProfPtValid s pr.wr2 pr.wz2 1 :=
                                        hI2.mp hc
                                       have hPrOk : HxsProfileValid s pr :=
                                        Or.inl ⟨hk0, hwp0Eq, hwp2Eq, hv0, hv2⟩
                                       sym =>
                                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr0
                                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz0
                                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr0
                                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr2
                                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz0
                                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz2
                                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr2
                                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz2
                                        fsteps_nogrp
                                        ftactic =>
                                         have hJp' := hJp () m ⟨rfl, hPrOk⟩
                                         simp only [np, hxsNormProfile, hk0,
                                          beq_self_eq_true, ↓reduceIte,
                                          show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
                                          hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add] at hJp' ⊢
                                         exact hJp'
                     · ftactic =>
                       have hk1 : pr.profileKind = 1 := by
                        have := congrArg BitVec.toNat hc
                        rw [hxs_bv64_ofNat_toNat hk64] at this; exact this
                       sym =>
                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr0
                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz0
                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lwp0
                        fsteps_nogrp
                        ftactic =>
                         apply wp_call_of_spec; apply hChkPt
                         dsimp only [vals, Arg.val, hxsCheckProfPtSpec]
                         refine ⟨s, pr.wr0, pr.wz0, pr.wp0, hOk, hSpecM,
                          hwr0R, hwz0R, hwp0R, rfl, rfl, rfl, fun rc0 hI0 => ?_⟩
                         sym =>
                          fsteps_nogrp
                          · ftactic =>
                            exact hF3.val fun h => by
                             rcases h.2.2 with ⟨h0, _⟩ | ⟨_, hv0, _⟩
                             · omega
                             · exact hc (hI0.mpr hv0)
                          · ftactic =>
                            have hv0 := hI0.mp hc
                            sym =>
                             fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr1
                             fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz1
                             fsteps_nogrp; ftactic => apply hxs_wp_load64 lwp1
                             fsteps_nogrp
                             ftactic =>
                              apply wp_call_of_spec; apply hChkPt
                              dsimp only [vals, Arg.val, hxsCheckProfPtSpec]
                              refine ⟨s, pr.wr1, pr.wz1, pr.wp1, hOk, hSpecM,
                               hwr1R, hwz1R, hwp1R, rfl, rfl, rfl, fun rc1 hI1 => ?_⟩
                              sym =>
                               fsteps_nogrp
                               · ftactic =>
                                 exact hF3.val fun h => by
                                  rcases h.2.2 with ⟨h0, _⟩ | ⟨_, _, hv1, _⟩
                                  · omega
                                  · exact hc (hI1.mpr hv1)
                               · ftactic =>
                                 have hv1 := hI1.mp hc
                                 sym =>
                                  fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr2
                                  fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz2
                                  fsteps_nogrp; ftactic => apply hxs_wp_load64 lwp2
                                  fsteps_nogrp
                                  ftactic =>
                                   apply wp_call_of_spec; apply hChkPt
                                   dsimp only [vals, Arg.val, hxsCheckProfPtSpec]
                                   refine ⟨s, pr.wr2, pr.wz2, pr.wp2, hOk, hSpecM,
                                    hwr2R, hwz2R, hwp2R, rfl, rfl, rfl, fun rc2 hI2 => ?_⟩
                                   sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      exact hF3.val fun h => by
                                       rcases h.2.2 with ⟨h0, _⟩ | ⟨_, _, _, hv2⟩
                                       · omega
                                       · exact hc (hI2.mpr hv2)
                                    · ftactic =>
                                      have hv2 := hI2.mp hc
                                      have hPrOk : HxsProfileValid s pr :=
                                       Or.inr ⟨hk1, hv0, hv1, hv2⟩
                                      sym =>
                                       fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr0
                                       fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz0
                                       fsteps_nogrp; ftactic => apply hxs_wp_load64 lwp0
                                       fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr1
                                       fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz1
                                       fsteps_nogrp; ftactic => apply hxs_wp_load64 lwp1
                                       fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr2
                                       fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz2
                                       fsteps_nogrp; ftactic => apply hxs_wp_load64 lwp2
                                       fsteps_nogrp
                                       ftactic =>
                                        have hJp' := hJp () m ⟨rfl, hPrOk⟩
                                        have hne : (pr.profileKind == 0) = false := by simp [hk1]
                                        simp only [np, hxsNormProfile, hne,
                                         Bool.false_eq_true, ↓reduceIte] at hJp' ⊢
                                        exact hJp'
                     · ftactic =>
                       rename_i hne0
                       exact hF3.val fun h => by
                        rcases h.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩
                        · exact hne0 (by rw [h0]; rfl)
                        · exact hc (by rw [h1]; rfl)

/-! ## 3. **[EXPORT 4]** `brep_hxs_twist_extrude_patch` -/

private noncomputable def hxsTwistBox (t : HxsTwistSpecModel) (g : HxsSeg2Model) :
  Nat → HxsBox3Model
  | 0 => { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0, scaleDen := 1 }
  | 1 =>
    let d2a2 := t.twistDen * t.twistDen + t.twistNum * t.twistNum
    hxsBoxStep (hxsBoxInit (hxsTwistPt t 0 g.x0 g.y0) d2a2 1) (hxsTwistPt t 0 g.x1 g.y1) d2a2
  | 2 =>
    let d2a2 := t.twistDen * t.twistDen + t.twistNum * t.twistNum
    let b1 := hxsBoxStep (hxsBoxInit (hxsTwistPt t 0 g.x0 g.y0) d2a2 1)
      (hxsTwistPt t 0 g.x1 g.y1) d2a2
    hxsBoxStep (hxsBoxStep b1 (hxsTwistPt t 1 g.x0 g.y0) d2a2) (hxsTwistPt t 1 g.x1 g.y1) d2a2
  | _ =>
    let d2 := t.twistDen * t.twistDen
    let d2a2 := d2 + t.twistNum * t.twistNum
    let b1 := hxsBoxStep (hxsBoxInit (hxsTwistPt t 0 g.x0 g.y0) d2a2 1)
      (hxsTwistPt t 0 g.x1 g.y1) d2a2
    let b2 := hxsBoxStep (hxsBoxStep b1 (hxsTwistPt t 1 g.x0 g.y0) d2a2)
      (hxsTwistPt t 1 g.x1 g.y1) d2a2
    hxsBoxStep (hxsBoxStep b2 (hxsTwistPt t 2 g.x0 g.y0) d2) (hxsTwistPt t 2 g.x1 g.y1) d2

private noncomputable def hxsTwistBoxMem (outPtr : BitVec 64) (t : HxsTwistSpecModel)
  (g : HxsSeg2Model) : Nat → Mem 64 → Prop
  | 0 => HxsWord64Slots (outPtr + 192#64) 6
  | k => HxsBox3BoundsAt (outPtr + 192#64) (hxsTwistBox t g k)

private noncomputable def hxsTwistLoopMem (outPtr : BitVec 64) (t : HxsTwistSpecModel)
  (g : HxsSeg2Model) (R : Mem 64 → Prop) : Nat → Mem 64 → Prop
  | 0 =>
    HxsWord64Slots outPtr 4 ⋆ HxsWord64Slots (outPtr + 32#64) 4 ⋆
    HxsWord64Slots (outPtr + 64#64) 4 ⋆ HxsWord64Slots (outPtr + 96#64) 4 ⋆
    HxsWord64Slots (outPtr + 128#64) 4 ⋆ HxsWord64Slots (outPtr + 160#64) 4 ⋆
    hxsTwistBoxMem outPtr t g 0 ⋆ R
  | 1 =>
    HxsCtrlPtAt outPtr (hxsTwistPt t 0 g.x0 g.y0) ⋆
    HxsCtrlPtAt (outPtr + 32#64) (hxsTwistPt t 0 g.x1 g.y1) ⋆
    HxsWord64Slots (outPtr + 64#64) 4 ⋆ HxsWord64Slots (outPtr + 96#64) 4 ⋆
    HxsWord64Slots (outPtr + 128#64) 4 ⋆ HxsWord64Slots (outPtr + 160#64) 4 ⋆
    hxsTwistBoxMem outPtr t g 1 ⋆ R
  | 2 =>
    HxsCtrlPtAt outPtr (hxsTwistPt t 0 g.x0 g.y0) ⋆
    HxsCtrlPtAt (outPtr + 32#64) (hxsTwistPt t 0 g.x1 g.y1) ⋆
    HxsCtrlPtAt (outPtr + 64#64) (hxsTwistPt t 1 g.x0 g.y0) ⋆
    HxsCtrlPtAt (outPtr + 96#64) (hxsTwistPt t 1 g.x1 g.y1) ⋆
    HxsWord64Slots (outPtr + 128#64) 4 ⋆ HxsWord64Slots (outPtr + 160#64) 4 ⋆
    hxsTwistBoxMem outPtr t g 2 ⋆ R
  | _ =>
    HxsCtrlPtAt outPtr (hxsTwistPt t 0 g.x0 g.y0) ⋆
    HxsCtrlPtAt (outPtr + 32#64) (hxsTwistPt t 0 g.x1 g.y1) ⋆
    HxsCtrlPtAt (outPtr + 64#64) (hxsTwistPt t 1 g.x0 g.y0) ⋆
    HxsCtrlPtAt (outPtr + 96#64) (hxsTwistPt t 1 g.x1 g.y1) ⋆
    HxsCtrlPtAt (outPtr + 128#64) (hxsTwistPt t 2 g.x0 g.y0) ⋆
    HxsCtrlPtAt (outPtr + 160#64) (hxsTwistPt t 2 g.x1 g.y1) ⋆
    hxsTwistBoxMem outPtr t g 3 ⋆ R

private theorem hxs_twist34_split (p : BitVec 64) :
  HxsWord64Slots p 34 =
    (HxsWord64Slots p 4 ⋆ HxsWord64Slots (p + 32#64) 4 ⋆
      HxsWord64Slots (p + 64#64) 4 ⋆ HxsWord64Slots (p + 96#64) 4 ⋆
      HxsWord64Slots (p + 128#64) 4 ⋆ HxsWord64Slots (p + 160#64) 4 ⋆
      HxsWord64Slots (p + 192#64) 6 ⋆ HxsWord64Slots (p + 240#64) 4) := by
  have hS := hxs_word64Slots_split
  rw [show (34 : Nat) = 4 + (4 + (4 + (4 + (4 + (4 + (6 + 4)))))) from rfl]
  simp only [hS, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl,
    show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl, BitVec.add_assoc]
  have h1 : (32#64 : BitVec 64) + 32#64 = 64#64 := rfl
  have h2 : (32#64 : BitVec 64) + 64#64 = 96#64 := rfl
  have h3 : (32#64 : BitVec 64) + 96#64 = 128#64 := rfl
  have h4 : (32#64 : BitVec 64) + 128#64 = 160#64 := rfl
  have h5 : (32#64 : BitVec 64) + 160#64 = 192#64 := rfl
  have h6 : (32#64 : BitVec 64) + (32#64 + (32#64 + (32#64 + (32#64 + (32#64 + 48#64))))) =
    240#64 := rfl
  simp only [h1, h2, h3, h4, h5, h6]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem hxs_twist_aabb_branch {P : Mem 64 → Prop} {outPtr : BitVec 64}
  {t : HxsTwistSpecModel} {g : HxsSeg2Model} {kv : Nat} (hk : kv < 3)
  {Ra0 : Mem 64 → Prop} {m1 : Mem 64} {mulV : Int}
  (h1 : (hxsTwistBoxMem outPtr t g kv ⋆ Ra0) m1)
  (hNext : ∀ m2, (HxsBox3BoundsAt (outPtr + 192#64)
    (if kv = 0 then hxsBoxInit (hxsTwistPt t 0 g.x0 g.y0) mulV 1
      else hxsBoxStep (hxsTwistBox t g kv) (hxsTwistPt t kv g.x0 g.y0) mulV) ⋆ Ra0) m2 → P m2) :
  ((if kv = 0 then 1#64 else 0#64) ≠ 0#64 ∧
    (HxsWord64Slots (outPtr + 192) 6 ⋆ Ra0) m1 ∧
    ∀ m2, (HxsBox3BoundsAt (outPtr + 192)
      (hxsBoxInit (hxsTwistPt t kv g.x0 g.y0) mulV 1) ⋆ Ra0) m2 → P m2) ∨
  (∃ b : HxsBox3Model, (if kv = 0 then 1#64 else 0#64) = 0#64 ∧
    (HxsBox3BoundsAt (outPtr + 192) b ⋆ Ra0) m1 ∧
    ∀ m2, (HxsBox3BoundsAt (outPtr + 192)
      (hxsBoxStep b (hxsTwistPt t kv g.x0 g.y0) mulV) ⋆ Ra0) m2 → P m2) := by
  have h192 : (192 : BitVec 64) = 192#64 := rfl
  have hK3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
  rcases hK3 with rfl | rfl | rfl
  · left; exact ⟨by decide, by rw [h192]; exact h1,
    fun m2 hB0 => hNext m2 (by rw [h192] at hB0; exact hB0)⟩
  · right; exact ⟨hxsTwistBox t g 1, by decide, by rw [h192]; exact h1,
    fun m2 hB0 => hNext m2 (by rw [h192] at hB0; exact hB0)⟩
  · right; exact ⟨hxsTwistBox t g 2, by decide, by rw [h192]; exact h1,
    fun m2 hB0 => hNext m2 (by rw [h192] at hB0; exact hB0)⟩

/-- 13. **[EXPORT 4]** `brep_hxs_twist_extrude_patch`: exact degree-`(2, 1)` rational `SO(2)`
twist-extruded helical gear flank patch generator. -/
public theorem hxs_twist_extrude_patch_wp (Γ : Env)
  (hFrame : Γ.Has "brep_hxs_check_frame" hxsCheckFrameSpec)
  (hTwPt : Γ.Has "brep_hxs_twist_pt" hxsTwistPtSpec)
  (hAabb : Γ.Has "brep_hxs_aabb_update" hxsAabbUpdateSpec) :
  ∀ xs m Q X, hxsTwistExtrudePatchSpec xs m Q X →
    Func.wp Γ brep_hxs_twist_extrude_patch.body xs m Q X := by
  dsimp only [brep_hxs_twist_extrude_patch, hxsTwistExtrudePatchSpec]
  rintro ⟨tPtr, gPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨t, g, R, hTNe, hGNe, hONe, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_hxs_twist_extrude_patch_body]
    rcases hNull with rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  · dsimp only at hTNe hGNe hONe hMem hRo hQ
    have hHold : HxsHoldPost (∀ rc m',
      (rc = 1#64 ↔ (HxsTwistSpecValid t ∧ HxsSeg2Valid g)) →
      (rc = 1#64 → (HxsTwistPatchAt outPtr (hxsTwistExtrudePatch t g) ⋆ R) m') →
      (rc ≠ 1#64 → (HxsWord64Slots outPtr 34 ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : HxsHoldPost (¬ (HxsTwistSpecValid t ∧ HxsSeg2Valid g) → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (hxs_fail3_iff hN)
        (fun h => absurd h (by decide)) (fun _ => hMem)⟩
    have hTwM := hxs_frame_twistSpec_main hMem (fun mR hr => (hRo mR hr).1)
    have hSegM := hxs_frame_seg2_main hMem (fun mR hr => (hRo mR hr).2)
    rcases hTwM with ⟨hFr, hzbR, hhR, haR, hdR, lzb, lh, la, ld⟩
    rcases hSegM with ⟨hx0R, hy0R, hx1R, hy1R, lx0, ly0, lx1, ly1⟩
    dsimp only [Func.wp, brep_hxs_twist_extrude_patch_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hFrame
        dsimp only [vals, Arg.val, hxsCheckFrameSpec]
        right; refine ⟨t.frame, hTNe, hFr, fun rc hIff => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hF3.val fun h => hc (hIff.mpr h.1.1)
          · ftactic =>
            have hFrOk : HxsFrameValid t.frame := hIff.mp hc
            clear hc hIff
            sym =>
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lzb
              fsteps_nogrp; ftactic => apply hxs_wp_load64 lh
              fsteps_nogrp; ftactic => apply hxs_wp_load64 la
              fsteps_nogrp; ftactic => apply hxs_wp_load64 ld
              fsteps_nogrp
              · ftactic => exact hF3.val fun h =>
                hxs_bv64_shift_fail hzbR (B := 16384) (by decide) hc h.1.2.1
              · ftactic =>
                have hlt := (hxs_bv64_slt_imm_iff hhR 1 (by decide)).mp hc
                exact hF3.val fun h => by have := h.1.2.2.1; omega
              · ftactic =>
                have hgt := (hxs_bv64_imm_slt_iff hhR 16384 (by decide)).mp hc
                exact hF3.val fun h => by have := h.1.2.2.2.1; omega
              · ftactic =>
                have hlt := (hxs_bv64_slt_imm_iff hdR 1 (by decide)).mp hc
                exact hF3.val fun h => by have := h.1.2.2.2.2.1; omega
              · ftactic =>
                have hgt := (hxs_bv64_imm_slt_iff hdR 16 (by decide)).mp hc
                exact hF3.val fun h => by have := h.1.2.2.2.2.2.1; omega
              · ftactic =>
                rename_i _ _ _ hd1 hd2
                have hD1 := hxs_bv64_slt_imm_false hdR 1 (by decide) hd1
                have hD2 := hxs_bv64_imm_slt_false hdR 16 (by decide) hd2
                rw [show (0 : BitVec 64) = 0#64 from rfl, hxs_bv64_ofInt_neg] at hc
                have hlt := (hxs_bv64_slt_iff haR (by unfold hxsInI64; omega)).mp hc
                exact hF3.val fun h => by have := h.1.2.2.2.2.2.2.1; omega
              · ftactic =>
                have hgt := (hxs_bv64_slt_iff hdR haR).mp hc
                exact hF3.val fun h => by have := h.1.2.2.2.2.2.2.2; omega
              · ftactic =>
                rename_i bzb hh1 hh2 hd1 hd2 ha1
                have hZb := hxs_bv64_shift_ok hzbR (B := 16384) (by decide) bzb
                have hH1 := hxs_bv64_slt_imm_false hhR 1 (by decide) hh1
                have hH2 := hxs_bv64_imm_slt_false hhR 16384 (by decide) hh2
                have hD1 := hxs_bv64_slt_imm_false hdR 1 (by decide) hd1
                have hD2 := hxs_bv64_imm_slt_false hdR 16 (by decide) hd2
                rw [show (0 : BitVec 64) = 0#64 from rfl, hxs_bv64_ofInt_neg] at ha1
                have hA1 := (hxs_bv64_slt_false_iff haR (by unfold hxsInI64; omega)).mp ha1
                have hA2 := (hxs_bv64_slt_false_iff hdR haR).mp hc
                have hTwOk : HxsTwistSpecValid t :=
                 ⟨hFrOk, hZb, hH1, hH2, hD1, hD2, hA1, hA2⟩
                sym =>
                 fsteps_nogrp; ftactic => apply hxs_wp_load64 lx0
                 fsteps_nogrp; ftactic => apply hxs_wp_load64 ly0
                 fsteps_nogrp; ftactic => apply hxs_wp_load64 lx1
                 fsteps_nogrp; ftactic => apply hxs_wp_load64 ly1
                 fsteps_nogrp
                 · ftactic => exact hF3.val fun h =>
                   hxs_bv64_shift_fail hx0R (B := 16384) (by decide) hc h.2.1
                 · ftactic => exact hF3.val fun h =>
                   hxs_bv64_shift_fail hy0R (B := 16384) (by decide) hc h.2.2.1
                 · ftactic => exact hF3.val fun h =>
                   hxs_bv64_shift_fail hx1R (B := 16384) (by decide) hc h.2.2.2.1
                 · ftactic => exact hF3.val fun h =>
                   hxs_bv64_shift_fail hy1R (B := 16384) (by decide) hc h.2.2.2.2
                 · ftactic =>
                   rename_i bx0 by0 bx1
                   have hX0 := hxs_bv64_shift_ok hx0R (B := 16384) (by decide) bx0
                   have hY0 := hxs_bv64_shift_ok hy0R (B := 16384) (by decide) by0
                   have hX1 := hxs_bv64_shift_ok hx1R (B := 16384) (by decide) bx1
                   have hY1 := hxs_bv64_shift_ok hy1R (B := 16384) (by decide) hc
                   have hSegOk : HxsSeg2Valid g := ⟨hX0, hY0, hX1, hY1⟩
                   rw [hxs_twist34_split] at hMem
                   let RTail : Mem 64 → Prop := HxsWord64Slots (outPtr + 240#64) 4 ⋆ R
                   have hRoTail : ∀ mT, RTail mT → HxsTwistSpecRoAt tPtr t mT := fun mT hmT =>
                    hxs_frame_twistSpec_main hmT (fun m0 hr => (hRo m0 hr).1)
                   have hInitM : hxsTwistLoopMem outPtr t g RTail 0 m := by
                    change (HxsWord64Slots outPtr 4 ⋆ HxsWord64Slots (outPtr + 32#64) 4 ⋆
                     HxsWord64Slots (outPtr + 64#64) 4 ⋆ HxsWord64Slots (outPtr + 96#64) 4 ⋆
                     HxsWord64Slots (outPtr + 128#64) 4 ⋆ HxsWord64Slots (outPtr + 160#64) 4 ⋆
                     HxsWord64Slots (outPtr + 192#64) 6 ⋆ RTail) m
                    dsimp only [RTail]; fperm hMem
                   clear hMem
                   floop_inv
                    (inv := fun (kBv, ()) ml =>
                     kBv.toNat ≤ 3 ∧ hxsTwistLoopMem outPtr t g RTail kBv.toNat ml)
                    (μ := fun (kBv, ()) => 3 - kBv.toNat)
                   · fjump; exact ⟨by decide, hInitM⟩
                   rename_i ml hIH hKLe hLoopM
                   sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hkLt : kBv.toNat < 3 := by
                       change kBv.toNat < (3#64 : BitVec 64).toNat at hc
                       have h3 : (3#64 : BitVec 64).toNat = 3 := rfl; omega
                      have hPrep : ∃ (kv : Nat) (hk : kv < 3)
                       (s0Ptr s1Ptr : BitVec 64) (Rrest : Mem 64 → Prop),
                       kBv = BitVec.ofNat 64 kv ∧
                       outPtr + (kBv * 2#64) * 32#64 = s0Ptr ∧
                       outPtr + (kBv * 2#64 + 1#64) * 32#64 = s1Ptr ∧
                       (HxsWord64Slots s0Ptr 4 ⋆ HxsWord64Slots s1Ptr 4 ⋆
                        hxsTwistBoxMem outPtr t g kv ⋆ Rrest) ml ∧
                       (∀ mR, Rrest mR → HxsTwistSpecRoAt tPtr t mR) ∧
                       (∀ m4,
                        (HxsCtrlPtAt s0Ptr (hxsTwistPt t kv g.x0 g.y0) ⋆
                         HxsCtrlPtAt s1Ptr (hxsTwistPt t kv g.x1 g.y1) ⋆
                         hxsTwistBoxMem outPtr t g (kv + 1) ⋆ Rrest) m4 →
                        hxsTwistLoopMem outPtr t g RTail (kv + 1) m4) := by
                       have hKC : kBv.toNat = 0 ∨ kBv.toNat = 1 ∨ kBv.toNat = 2 := by omega
                       rcases hKC with h0 | h1 | h2
                       · rw [h0] at hLoopM; simp only [hxsTwistLoopMem] at hLoopM
                         have hke : kBv = 0#64 := BitVec.eq_of_toNat_eq h0
                         exact ⟨0, by omega, outPtr, outPtr + 32#64,
                          HxsWord64Slots (outPtr + 64#64) 4 ⋆
                          HxsWord64Slots (outPtr + 96#64) 4 ⋆
                          HxsWord64Slots (outPtr + 128#64) 4 ⋆
                          HxsWord64Slots (outPtr + 160#64) 4 ⋆ RTail,
                          hke, by rw [hke]; simp, by rw [hke]; simp,
                          by fperm hLoopM,
                          fun mR hmR =>
                            hxs_frame_twistSpec_main (fperm% hmR : (_ ⋆ RTail) mR) hRoTail,
                          fun m4 h4 => by simp only [hxsTwistLoopMem]; fperm h4⟩
                       · rw [h1] at hLoopM; simp only [hxsTwistLoopMem] at hLoopM
                         have hke : kBv = 1#64 := BitVec.eq_of_toNat_eq h1
                         exact ⟨1, by omega, outPtr + 64#64, outPtr + 96#64,
                          HxsCtrlPtAt outPtr (hxsTwistPt t 0 g.x0 g.y0) ⋆
                          HxsCtrlPtAt (outPtr + 32#64) (hxsTwistPt t 0 g.x1 g.y1) ⋆
                          HxsWord64Slots (outPtr + 128#64) 4 ⋆
                          HxsWord64Slots (outPtr + 160#64) 4 ⋆ RTail,
                          hke, by rw [hke]; simp, by rw [hke]; simp,
                          by fperm hLoopM,
                          fun mR hmR =>
                            hxs_frame_twistSpec_main (fperm% hmR : (_ ⋆ RTail) mR) hRoTail,
                          fun m4 h4 => by simp only [hxsTwistLoopMem]; fperm h4⟩
                       · rw [h2] at hLoopM; simp only [hxsTwistLoopMem] at hLoopM
                         have hke : kBv = 2#64 := BitVec.eq_of_toNat_eq h2
                         exact ⟨2, by omega, outPtr + 128#64, outPtr + 160#64,
                          HxsCtrlPtAt outPtr (hxsTwistPt t 0 g.x0 g.y0) ⋆
                          HxsCtrlPtAt (outPtr + 32#64) (hxsTwistPt t 0 g.x1 g.y1) ⋆
                          HxsCtrlPtAt (outPtr + 64#64) (hxsTwistPt t 1 g.x0 g.y0) ⋆
                          HxsCtrlPtAt (outPtr + 96#64) (hxsTwistPt t 1 g.x1 g.y1) ⋆ RTail,
                          hke, by rw [hke]; simp, by rw [hke]; simp,
                          by fperm hLoopM,
                          fun mR hmR =>
                            hxs_frame_twistSpec_main (fperm% hmR : (_ ⋆ RTail) mR) hRoTail,
                          fun m4 h4 => by simp only [hxsTwistLoopMem]; fperm h4⟩
                      obtain ⟨kv, hk, s0Ptr, s1Ptr, Rrest, hEqK, hA0, hA1, hSl, hRoR,
                        hClose⟩ := hPrep
                      subst hEqK; subst hA0; subst hA1
                      let mulV : Int := if kv = 2 then t.twistDen * t.twistDen
                       else t.twistDen * t.twistDen + t.twistNum * t.twistNum
                      apply wp_join_state (α := Unit)
                       (proj := fun _ => (BitVec.ofInt 64 mulV, ()))
                       (Inv := fun _ m' => ml = m')
                      · rintro _ _ _ rfl
                        sym =>
                         fsteps_nogrp
                         ftactic =>
                          apply wp_call_of_spec; apply hTwPt
                          dsimp only [vals, Arg.val, hxsTwistPtSpec]
                          let Rp0 : Mem 64 → Prop :=
                           HxsWord64Slots (outPtr + (BitVec.ofNat 64 kv * 2#64 + 1#64) * 32#64) 4 ⋆
                           hxsTwistBoxMem outPtr t g kv ⋆ Rrest
                          refine ⟨t, kv, g.x0, g.y0, Rp0, rfl, rfl, rfl, hTwOk, hk,
                           hX0, hY0, by dsimp only [Rp0]; fperm hSl,
                           fun mR hmR => by
                            dsimp only [Rp0] at hmR
                            exact hxs_frame_twistSpec_main (fperm% hmR : (_ ⋆ Rrest) mR) hRoR,
                           fun m1 hP0 => ?_⟩
                          sym =>
                           fsteps_nogrp
                           ftactic =>
                            apply wp_join_state (α := Unit)
                             (proj := fun _ => (if kv = 0 then 1#64 else 0#64, ()))
                             (Inv := fun _ m' => m1 = m')
                            · rintro _ _ _ rfl
                              sym =>
                               fsteps_nogrp
                               ftactic =>
                                apply wp_call_of_spec; apply hAabb
                                dsimp only [vals, Arg.val, hxsAabbUpdateSpec]
                                have hBd0 := hxs_twistPt_inI64 hTwOk hk hX0 hY0
                                have hBd1 := hxs_twistPt_inI64 hTwOk hk hX1 hY1
                                let Ra0 : Mem 64 → Prop :=
                                 HxsCtrlPtAt (outPtr + BitVec.ofNat 64 kv * 2#64 * 32#64)
                                  (hxsTwistPt t kv g.x0 g.y0) ⋆
                                 HxsWord64Slots (outPtr + (BitVec.ofNat 64 kv * 2#64 +
                                   1#64) * 32#64) 4 ⋆
                                 Rrest
                                have h192 : (192 : BitVec 64) = 192#64 := rfl
                                refine ⟨hxsTwistPt t kv g.x0 g.y0, mulV, Ra0, rfl,
                                 hBd0.2.2.2.2.1, hBd0.2.2.2.2.2.1, hBd0.2.2.2.2.2.2,
                                 fun mR hmR => by
                                  dsimp only [Ra0] at hmR
                                  exact hxs_frame_ctrlPt (fperm% hmR : (_ ⋆ HxsCtrlPtAt _ _) mR)
                                   (fun _ hp => hxs_ctrlPtAt_to_ro hp), ?_⟩
                                let bMid : HxsBox3Model :=
                                 if kv = 0 then hxsBoxInit (hxsTwistPt t 0 g.x0 g.y0) mulV 1
                                 else hxsBoxStep (hxsTwistBox t g kv) (hxsTwistPt t kv g.x0 g.y0)
                                   mulV
                                have hBoxNext : hxsBoxStep bMid (hxsTwistPt t kv g.x1 g.y1) mulV =
                                 hxsTwistBox t g (kv + 1) := by
                                 have hK3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
                                 rcases hK3 with rfl | rfl | rfl <;> rfl
                                apply hxs_twist_aabb_branch hk (by
                                  dsimp only [Rp0, Ra0] at hP0 ⊢; fperm hP0)
                                intro m2 hB0
                                sym =>
                                 fsteps_nogrp
                                 ftactic =>
                                  apply wp_call_of_spec; apply hTwPt
                                  dsimp only [vals, Arg.val, hxsTwistPtSpec]
                                  let Rp1 : Mem 64 → Prop :=
                                   HxsCtrlPtAt (outPtr + BitVec.ofNat 64 kv * 2#64 * 32#64)
                                    (hxsTwistPt t kv g.x0 g.y0) ⋆
                                   HxsBox3BoundsAt (outPtr + 192#64) bMid ⋆ Rrest
                                  refine ⟨t, kv, g.x1, g.y1, Rp1, rfl, rfl, rfl, hTwOk,
                                   hk, hX1, hY1, by dsimp only [Ra0, Rp1] at hB0 ⊢; fperm hB0,
                                   fun mR hmR => by
                                    dsimp only [Rp1] at hmR
                                    exact hxs_frame_twistSpec_main (fperm% hmR : (_ ⋆
                                      Rrest) mR) hRoR,
                                   fun m3 hP1 => ?_⟩
                                  sym =>
                                   fsteps_nogrp
                                   ftactic =>
                                    apply wp_call_of_spec; apply hAabb
                                    dsimp only [vals, Arg.val, hxsAabbUpdateSpec]
                                    let Ra1 : Mem 64 → Prop :=
                                     HxsCtrlPtAt (outPtr + BitVec.ofNat 64 kv * 2#64 * 32#64)
                                      (hxsTwistPt t kv g.x0 g.y0) ⋆
                                     HxsCtrlPtAt (outPtr + (BitVec.ofNat 64 kv * 2#64 +
                                       1#64) * 32#64)
                                      (hxsTwistPt t kv g.x1 g.y1) ⋆ Rrest
                                    refine ⟨hxsTwistPt t kv g.x1 g.y1, mulV, Ra1, rfl,
                                     hBd1.2.2.2.2.1, hBd1.2.2.2.2.2.1, hBd1.2.2.2.2.2.2,
                                     fun mR hmR => by
                                      dsimp only [Ra1] at hmR
                                      rw [show (2 : BitVec 64) = 2#64 from rfl,
                                       show (1 : BitVec 64) = 1#64 from rfl,
                                       show (32 : BitVec 64) = 32#64 from rfl]
                                      exact hxs_frame_ctrlPt
                                       (fperm% hmR :
                                        (_ ⋆ HxsCtrlPtAt
                                         (outPtr + (BitVec.ofNat 64 kv * 2#64 +
                                           1#64) * 32#64) _) mR)
                                       (fun _ hp => hxs_ctrlPtAt_to_ro hp),
                                     Or.inr ⟨bMid, rfl, by
                                       rw [h192]; dsimp only [Rp1, Ra1] at hP1 ⊢
                                       fperm hP1,
                                      fun m4 hB1 => ?_⟩⟩
                                    sym =>
                                     fsteps_nogrp
                                     · ftactic =>
                                       have hK3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
                                       rcases hK3 with rfl | rfl | rfl <;> decide
                                     · ftactic =>
                                       rw [h192, hBoxNext] at hB1
                                       have hK3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
                                       rcases hK3 with rfl | rfl | rfl <;>
                                        exact ⟨by decide, hClose m4 (by
                                          simp only [Ra1, hxsTwistBoxMem] at hB1 ⊢; fperm hB1)⟩
                            · intro Jf hJf
                              have hJf' := hJf () m1 rfl
                              have hK3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
                              clear hTwOk hSegOk hSl hP0 hRo hRoR hRoTail hClose hIH hLoopM hHold
                                hF3
                              rcases hK3 with rfl | rfl | rfl <;>
                               (sym => fsteps; ftactic => simpa using hJf')
                      · intro Jm hJm
                        have hJm' := hJm () ml rfl
                        have hK3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
                        clear hTwOk hSegOk hSl hRo hRoR hRoTail hClose hIH hLoopM hHold hF3
                        rcases hK3 with rfl | rfl | rfl <;>
                         (sym => fsteps; ftactic =>
                          simp only [mulV, hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add] at hJm' ⊢;
                          simpa using hJm')
                    · ftactic =>
                      have hk3 : kBv.toNat = 3 := by
                       change ¬ kBv.toNat < (3#64 : BitVec 64).toNat at hc
                       have h3 : (3#64 : BitVec 64).toNat = 3 := rfl; omega
                      rw [hk3] at hLoopM; simp only [hxsTwistLoopMem, RTail] at hLoopM
                      obtain ⟨w0, w1, w2, w3, hTail⟩ := hxs_word64Slots_unpack4
                       (fperm% hLoopM : (HxsWord64Slots (outPtr + 240#64) 4 ⋆ _) _)
                      have hTwEnd := hxs_frame_twistSpec_main (fperm% hTail : (_ ⋆ R) _)
                       (fun m0 hr => (hRo m0 hr).1)
                      sym =>
                       fsteps_nogrp
                       ftactic =>
                        apply hxs_wp_load64
                          hTwEnd.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                       fsteps_nogrp
                       ftactic =>
                        rename_i mEnd hmEnd
                        have hOut : (HxsTwistPatchAt outPtr
                         (hxsTwistExtrudePatch t g) ⋆ R) mEnd := by
                         let d2 := t.twistDen * t.twistDen
                         let d2a2 := d2 + t.twistNum * t.twistNum
                         have hBoxEq : (hxsTwistExtrudePatch t g).aabb =
                          { hxsTwistBox t g 3 with
                           scaleDen := 2 * d2 * d2a2 * t.frame.frameScale } := by
                          dsimp only [hxsTwistExtrudePatch, hxsBoxOfScaledPts,
                           hxsTwistBox, List.foldl, d2, d2a2]
                          simp only [hxs_boxStep_with_sd, hxs_boxInit_with_sd]
                         have hd1I : (1 : Int) ≤ t.twistDen := hTwOk.2.2.2.2.1
                         have hd2I : t.twistDen ≤ (16 : Int) := hTwOk.2.2.2.2.2.1
                         have ha1I : -t.twistDen ≤ t.twistNum := hTwOk.2.2.2.2.2.2.1
                         have ha2I : t.twistNum ≤ t.twistDen := hTwOk.2.2.2.2.2.2.2
                         have hd2B := hxs_in_range_prod (a := t.twistDen) (b := t.twistDen)
                          (A := 16) (B := 16) (by omega) (by omega)
                         have ha2B := hxs_in_range_prod (a := t.twistNum) (b := t.twistNum)
                          (A := 16) (B := 16) (by omega) (by omega)
                         have hd2a2P := hxs_in_range_prod (a := d2) (b := d2a2)
                          (A := 256) (B := 512) (by omega) (by omega)
                         have hSdB := hxs_in_range_prod
                          (a := 2 * d2 * d2a2) (b := t.frame.frameScale)
                          (A := 262144) (B := 1024)
                          (by rw [Int.mul_assoc]; omega)
                          (by have := hFrOk.1; have := hFrOk.2.1; omega)
                         have hSdIn : hxsInI64 (2 * d2 * d2a2 * t.frame.frameScale) :=
                          hxs_in64_of_bound hSdB (by decide)
                         rw [show outPtr + 240#64 + 8#64 = outPtr + 248#64 by
                          rw [BitVec.add_assoc]; rfl,
                          show outPtr + 240#64 + 16#64 = outPtr + 256#64 by
                           rw [BitVec.add_assoc]; rfl,
                          show outPtr + 240#64 + 24#64 = outPtr + 264#64 by
                           rw [BitVec.add_assoc]; rfl,
                          show (2#64 : BitVec 64) = BitVec.ofInt 64 2 from rfl] at hmEnd
                         simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add,
                          hxsTwistBoxMem] at hmEnd
                         have hB0 : ((HxsBox3BoundsAt (outPtr + 192#64)
                          (hxsTwistExtrudePatch t g).aabb ⋆
                          cell64 (outPtr + 192#64 + 48#64)
                           (BitVec.ofInt 64 (2 * d2 * d2a2 * t.frame.frameScale))) ⋆
                          (HxsCtrlPtAt outPtr (hxsTwistPt t 0 g.x0 g.y0) ⋆
                           HxsCtrlPtAt (outPtr + 32#64) (hxsTwistPt t 0 g.x1 g.y1) ⋆
                           HxsCtrlPtAt (outPtr + 64#64) (hxsTwistPt t 1 g.x0 g.y0) ⋆
                           HxsCtrlPtAt (outPtr + 96#64) (hxsTwistPt t 1 g.x1 g.y1) ⋆
                           HxsCtrlPtAt (outPtr + 128#64) (hxsTwistPt t 2 g.x0 g.y0) ⋆
                           HxsCtrlPtAt (outPtr + 160#64) (hxsTwistPt t 2 g.x1 g.y1) ⋆
                           cell64 (outPtr + 248#64) (BitVec.ofInt 64 (g.x0 * g.x0 + g.y0 * g.y0)) ⋆
                           cell64 (outPtr + 256#64) (BitVec.ofInt 64 (g.x1 * g.x1 + g.y1 * g.y1)) ⋆
                           cell64 (outPtr + 264#64) (BitVec.ofInt 64 (t.zBase + t.height)) ⋆ R))
                          mEnd := by
                          rw [show outPtr + 192#64 + 48#64 = outPtr + 240#64 by
                           rw [BitVec.add_assoc]; rfl, hBoxEq]
                          fperm [HxsBox3BoundsAt] hmEnd
                         have hBoxAt : (HxsBox3At (outPtr + 192#64)
                          (hxsTwistExtrudePatch t g).aabb ⋆ _) mEnd :=
                          hxs_sep_weaken_l hB0 fun m0 hm0 => ⟨hSdIn, hm0⟩
                         have hFinal : ((HxsArrayAt 32 HxsCtrlPtAt outPtr
                          (hxsTwistExtrudePatch t g).pts ⋆
                          HxsBox3At (outPtr + 192#64) (hxsTwistExtrudePatch t g).aabb ⋆
                          cell64 (outPtr + 248#64) (BitVec.ofInt 64 (g.x0 * g.x0 + g.y0 * g.y0)) ⋆
                          cell64 (outPtr + 256#64) (BitVec.ofInt 64 (g.x1 * g.x1 + g.y1 * g.y1)) ⋆
                          cell64 (outPtr + 264#64) (BitVec.ofInt 64 (t.zBase + t.height))) ⋆ R)
                          mEnd := by
                          simp only [hxsTwistExtrudePatch, HxsArrayAt, BitVec.add_assoc,
                           show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl,
                           show (64#64 : BitVec 64) + 32#64 = 96#64 from rfl,
                           show (96#64 : BitVec 64) + 32#64 = 128#64 from rfl,
                           show (128#64 : BitVec 64) + 32#64 = 160#64 from rfl]
                          fperm hBoxAt
                         refine hxs_sep_weaken_l hFinal fun m0 hm0 => ?_
                         have hr0 := hxs_in_range_prod (A := 16384) (B := 16384) hX0 hX0
                         have hr0y := hxs_in_range_prod (A := 16384) (B := 16384) hY0 hY0
                         have hr1 := hxs_in_range_prod (A := 16384) (B := 16384) hX1 hX1
                         have hr1y := hxs_in_range_prod (A := 16384) (B := 16384) hY1 hY1
                         have hsq : (16384 : Int) * 16384 = 268435456 := rfl
                         rw [hsq] at hr0 hr0y hr1 hr1y
                         have hzbI := hTwOk.2.1
                         have hh1I := hTwOk.2.2.1
                         have hh2I := hTwOk.2.2.2.1
                         exact ⟨rfl,
                          by change hxsInI64 (g.x0 * g.x0 + g.y0 * g.y0); unfold hxsInI64; omega,
                          by change hxsInI64 (g.x1 * g.x1 + g.y1 * g.y1); unfold hxsInI64; omega,
                          by
                            change hxsInI64 (t.zBase + t.height)
                            unfold hxsInCoordBound at hzbI; unfold hxsInI64; omega,
                          hm0⟩
                        exact hHold.val 1#64 mEnd
                         ⟨fun _ => ⟨hTwOk, hSegOk⟩, fun _ => rfl⟩
                         (fun _ => hOut) (fun h => absurd rfl h)

/-! ## 4. **[EXPORT 5]** `brep_hxs_eval_helix_aabb_and_seams` -/

private theorem hxs_globalAabb_take_step {ps : List HxsThreadPatchModel} {q : Nat}
  (hq0 : 0 < q) (hq : q < ps.length) :
  hxsGlobalAabb (ps.take (q + 1)) =
    hxsMergeBox (hxsGlobalAabb (ps.take q)) (ps[q]'hq).aabb := by
  cases ps with
  | nil => simp at hq
  | cons p0 rest =>
    cases q with
    | zero => omega
    | succ q' =>
      have htake : (p0 :: rest).take (q' + 2) = p0 :: rest.take (q' + 1) := rfl
      have htake' : (p0 :: rest).take (q' + 1) = p0 :: rest.take q' := rfl
      have hsplit : rest.take (q' + 1) = rest.take q' ++ [rest[q']'(by simp at hq; omega)] := by
        rw [List.take_succ_eq_append_getElem (by simp at hq; omega)]
      rw [htake, htake', hxsGlobalAabb, hxsGlobalAabb, hsplit, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rfl

private theorem hxs_asm_min_if_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
  {m : Mem 64} {psPtr qBv : BitVec 64} {off : BitVec 64} {cur pVal : Int}
  {k : Tup Val [i64] → Expr Val Cont rs}
  (hCurR : hxsInI64 cur) (hValR : hxsInI64 pVal)
  (hLd : loadVal m i64 (psPtr + qBv * 480 + off) = some (BitVec.ofInt 64 pVal))
  (hK : wp Γ Q X (k (BitVec.ofInt 64 (if pVal < cur then pVal else cur), PUnit.unit)) m) :
  wp Γ Q X
    (Expr.group (fun _ => Blocks.cons k Blocks.nil)
      (fun Js =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var qBv, Arg.imm 480, PUnit.unit) } fun o1 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var psPtr, Arg.var o1.fst, PUnit.unit) } fun p1 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p1.fst, Arg.imm off, PUnit.unit) } fun a1 =>
        Expr.load i64 (Arg.var a1.fst) fun ld1 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
          args := (Arg.var ld1, Arg.var (BitVec.ofInt 64 cur), PUnit.unit) } fun c =>
        Expr.jnz (Arg.var c.fst)
          (Expr.let_ {
            sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var qBv, Arg.imm 480, PUnit.unit) } fun o2 =>
            Expr.let_ {
              sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var psPtr, Arg.var o2.fst, PUnit.unit) } fun p2 =>
            Expr.let_ {
              sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var p2.fst, Arg.imm off, PUnit.unit) } fun a2 =>
            Expr.load i64 (Arg.var a2.fst) fun ld2 =>
            Expr.jump Js.fst (Arg.var ld2, PUnit.unit))
          (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 cur), PUnit.unit)))) m := by
  apply wp_join_state (α := Unit)
    (proj := fun _ => (BitVec.ofInt 64 (if pVal < cur then pVal else cur), PUnit.unit))
    (Inv := fun _ ml => m = ml)
  · rintro _ _ _ rfl; exact hK
  · intro J hJ
    sym =>
      fsteps_nogrp; ftactic => apply hxs_wp_load64 hLd
      fsteps_nogrp
      · ftactic =>
        have hlt := (hxs_bv64_slt_iff hValR hCurR).mp hc
        sym =>
          fsteps_nogrp; ftactic => apply hxs_wp_load64 hLd
          fsteps_nogrp
          ftactic =>
            have hJ' := hJ () m rfl
            rw [ite_eq_left hlt] at hJ'; exact hJ'
      · ftactic =>
        have hge := (hxs_bv64_slt_false_iff hValR hCurR).mp hc
        have hJ' := hJ () m rfl
        rw [ite_eq_right (by omega : ¬ pVal < cur)] at hJ'; exact hJ'

private theorem hxs_asm_max_if_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
  {m : Mem 64} {psPtr qBv : BitVec 64} {off : BitVec 64} {cur pVal : Int}
  {k : Tup Val [i64] → Expr Val Cont rs}
  (hCurR : hxsInI64 cur) (hValR : hxsInI64 pVal)
  (hLd : loadVal m i64 (psPtr + qBv * 480 + off) = some (BitVec.ofInt 64 pVal))
  (hK : wp Γ Q X (k (BitVec.ofInt 64 (if cur < pVal then pVal else cur), PUnit.unit)) m) :
  wp Γ Q X
    (Expr.group (fun _ => Blocks.cons k Blocks.nil)
      (fun Js =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var qBv, Arg.imm 480, PUnit.unit) } fun o1 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var psPtr, Arg.var o1.fst, PUnit.unit) } fun p1 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p1.fst, Arg.imm off, PUnit.unit) } fun a1 =>
        Expr.load i64 (Arg.var a1.fst) fun ld1 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
          args := (Arg.var ld1, Arg.var (BitVec.ofInt 64 cur), PUnit.unit) } fun c =>
        Expr.jnz (Arg.var c.fst)
          (Expr.let_ {
            sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var qBv, Arg.imm 480, PUnit.unit) } fun o2 =>
            Expr.let_ {
              sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var psPtr, Arg.var o2.fst, PUnit.unit) } fun p2 =>
            Expr.let_ {
              sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var p2.fst, Arg.imm off, PUnit.unit) } fun a2 =>
            Expr.load i64 (Arg.var a2.fst) fun ld2 =>
            Expr.jump Js.fst (Arg.var ld2, PUnit.unit))
          (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 cur), PUnit.unit)))) m := by
  apply wp_join_state (α := Unit)
    (proj := fun _ => (BitVec.ofInt 64 (if cur < pVal then pVal else cur), PUnit.unit))
    (Inv := fun _ ml => m = ml)
  · rintro _ _ _ rfl; exact hK
  · intro J hJ
    sym =>
      fsteps_nogrp; ftactic => apply hxs_wp_load64 hLd
      fsteps_nogrp
      · ftactic =>
        have hgt := (hxs_bv64_slt_iff hCurR hValR).mp hc
        sym =>
          fsteps_nogrp; ftactic => apply hxs_wp_load64 hLd
          fsteps_nogrp
          ftactic =>
            have hJ' := hJ () m rfl
            rw [ite_eq_left hgt] at hJ'; exact hJ'
      · ftactic =>
        have hle := (hxs_bv64_slt_false_iff hCurR hValR).mp hc
        have hJ' := hJ () m rfl
        rw [ite_eq_right (by omega : ¬ cur < pVal)] at hJ'; exact hJ'

private theorem hxs_asm_mkCert {outPtr : BitVec 64} {ps : List HxsThreadPatchModel}
  {scale0 : Int} {R : Mem 64 → Prop} {mEnd : Mem 64}
  (hLen1 : 1 ≤ ps.length) (hLen128 : ps.length ≤ 128)
  (hs01 : 1 ≤ scale0) (hs02 : scale0 ≤ 589824)
  (hSdGlobal : (hxsGlobalAabb ps).scaleDen = scale0)
  (hxlo : hxsInI64 (hxsGlobalAabb ps).xmin) (hxhi : hxsInI64 (hxsGlobalAabb ps).xmax)
  (hylo : hxsInI64 (hxsGlobalAabb ps).ymin) (hyhi : hxsInI64 (hxsGlobalAabb ps).ymax)
  (hzlo : hxsInI64 (hxsGlobalAabb ps).zmin) (hzhi : hxsInI64 (hxsGlobalAabb ps).zmax)
  (hmEnd :
    (cell64 outPtr (BitVec.ofInt 64 (hxsGlobalAabb ps).xmin) ⋆
      cell64 (outPtr + 8#64) (BitVec.ofInt 64 (hxsGlobalAabb ps).xmax) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofInt 64 (hxsGlobalAabb ps).ymin) ⋆
      cell64 (outPtr + 24#64) (BitVec.ofInt 64 (hxsGlobalAabb ps).ymax) ⋆
      cell64 (outPtr + 32#64) (BitVec.ofInt 64 (hxsGlobalAabb ps).zmin) ⋆
      cell64 (outPtr + 40#64) (BitVec.ofInt 64 (hxsGlobalAabb ps).zmax) ⋆
      cell64 (outPtr + 48#64) (BitVec.ofInt 64 scale0) ⋆
      cell64 (outPtr + 56#64) (BitVec.ofNat 64 ps.length) ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 (ps.length - 1)) ⋆
      cell64 (outPtr + 72#64)
        (BitVec.ofNat 64 (if ps.length > 4 then ps.length - 4 else 0)) ⋆ R) mEnd) :
  (HxsAssemblyCertAt outPtr (hxsEvalAssemblyCert ps) ⋆ R) mEnd := by
  have hB : (HxsBox3BoundsAt outPtr (hxsGlobalAabb ps) ⋆
    (cell64 (outPtr + 48#64) (BitVec.ofInt 64 (hxsGlobalAabb ps).scaleDen) ⋆
      cell64 (outPtr + 56#64) (BitVec.ofNat 64 ps.length) ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 (ps.length - 1)) ⋆
      cell64 (outPtr + 72#64)
        (BitVec.ofNat 64 (if ps.length > 4 then ps.length - 4 else 0)) ⋆ R)) mEnd := by
    rw [hSdGlobal]
    exact hxs_sep_weaken_l (by fperm hmEnd) fun m0 hm0 =>
      ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi, hm0⟩
  have hB2 : (HxsBox3At outPtr (hxsGlobalAabb ps) ⋆
    (cell64 (outPtr + 56#64) (BitVec.ofNat 64 ps.length) ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 (ps.length - 1)) ⋆
      cell64 (outPtr + 72#64)
        (BitVec.ofNat 64 (if ps.length > 4 then ps.length - 4 else 0)) ⋆ R)) mEnd :=
    hxs_sep_weaken_l (by fperm hB) fun m0 hm0 =>
      ⟨by rw [hSdGlobal]; unfold hxsInI64; omega, hm0⟩
  have hB3 : ((HxsBox3At outPtr (hxsGlobalAabb ps) ⋆
    cell64 (outPtr + 56#64) (BitVec.ofNat 64 ps.length) ⋆
    cell64 (outPtr + 64#64) (BitVec.ofNat 64 (ps.length - 1)) ⋆
    cell64 (outPtr + 72#64)
      (BitVec.ofNat 64 (if ps.length > 4 then ps.length - 4 else 0))) ⋆ R) mEnd := by
    fperm hB2
  exact hxs_sep_weaken_l hB3 fun m0 hm0 => by
    unfold HxsAssemblyCertAt hxsEvalAssemblyCert; dsimp only
    exact ⟨by omega, by omega, by split <;> omega, hm0⟩

private theorem hxs_asm_sub_mul480 {qBv : BitVec 64} {c : Nat} (hc : c ≤ qBv.toNat)
  (hq : qBv.toNat ≤ 128) :
  (qBv - BitVec.ofNat 64 c) * 480#64 = BitVec.ofNat 64 (480 * (qBv.toNat - c)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_sub, hxs_bv64_ofNat_toNat (by omega),
    show (480#64 : BitVec 64).toNat = 480 from rfl, hxs_bv64_ofNat_toNat (by omega)]
  have : (2 ^ 64 - c + qBv.toNat) % 2 ^ 64 = qBv.toNat - c := by omega
  rw [this, Nat.mod_eq_of_lt (by omega)]; omega

private theorem hxs_globalAabb_scaleDen {ps : List HxsThreadPatchModel} (h1 : 1 ≤ ps.length) :
  (hxsGlobalAabb ps).scaleDen = (ps[0]'(by omega)).aabb.scaleDen := by
  cases ps with
  | nil => simp at h1
  | cons p0 rest =>
    change (rest.foldl (fun a cur => hxsMergeBox a cur.aabb) p0.aabb).scaleDen = p0.aabb.scaleDen
    have hFold : ∀ (xs : List HxsThreadPatchModel) (acc : HxsBox3Model),
      (xs.foldl (fun a cur => hxsMergeBox a cur.aabb) acc).scaleDen = acc.scaleDen := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
    rw [hFold]

/-- 16. **[EXPORT 5]** `brep_hxs_eval_helix_aabb_and_seams`: whole-helix multi-turn `C⁰` seam,
axial monotonicity, turn-to-turn non-overlap, convex-hull, & global 3D AABB certifier. -/
public theorem hxs_eval_helix_aabb_and_seams_wp (Γ : Env)
  (hChkAabb : Γ.Has "brep_hxs_check_patch_aabb" hxsCheckPatchAabbSpec)
  (hChkSeam : Γ.Has "brep_hxs_check_seam" hxsCheckSeamSpec) :
  ∀ xs m Q X, hxsEvalHelixAabbAndSeamsSpec xs m Q X →
    Func.wp Γ brep_hxs_eval_helix_aabb_and_seams.body xs m Q X := by
  dsimp only [brep_hxs_eval_helix_aabb_and_seams, hxsEvalHelixAabbAndSeamsSpec]
  rintro ⟨psPtr, nBv, outPtr, ⟨⟩⟩ m Q X
    (⟨hBad, hQ3⟩ | ⟨ps, R, hPNe, hONe, hLen1, hLen128, rfl, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_hxs_eval_helix_aabb_and_seams_body]
    dsimp only at hBad
    rcases hBad with rfl | rfl | hLt1 | hGt128
    · sym => fsteps_nogrp
    · sym => fsteps_nogrp
    · have h0 : nBv = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
      subst h0; sym => fsteps_nogrp
    · sym => fsteps_nogrp
  · dsimp only at hPNe hONe hLen1 hLen128 hMem hRo hQ
    have hHold : HxsHoldPost (∀ rc m',
      (rc = 1#64 ↔ HxsAssemblyValid ps) →
      (rc = 1#64 → (HxsAssemblyCertAt outPtr (hxsEvalAssemblyCert ps) ⋆ R) m') →
      (rc ≠ 1#64 → (HxsWord64Slots outPtr 10 ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF6 : HxsHoldPost (¬ HxsAssemblyValid ps → Q (6#64, ()) m) :=
      ⟨fun hN => hHold.val 6#64 m (hxs_fail6_iff hN)
        (fun h => absurd h (by decide)) (fun _ => hMem)⟩
    have hArrM := hxs_frame_patchArr_main hMem hRo
    have hp0Ro := hArrM.2 0 (by omega)
    have hsd0R := hp0Ro.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
    have lsd0 : loadVal m i64 (psPtr + 0#64 * 480 + 432) =
      some (BitVec.ofInt 64 (ps[0]'(by omega)).aabb.scaleDen) := by
      have h := hp0Ro.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
        show (0#64 : BitVec 64) * 480 = 0#64 from rfl, BitVec.add_zero,
        BitVec.add_assoc, show (384#64 : BitVec 64) + 48#64 = 432#64 from rfl,
        show (432 : BitVec 64) = 432#64 from rfl] using h
    let scale0 := (ps[0]'(by omega)).aabb.scaleDen
    dsimp only [Func.wp, brep_hxs_eval_helix_aabb_and_seams_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply hxs_wp_load64 lsd0
          fsteps_nogrp
          · ftactic =>
            have hlt := (hxs_bv64_slt_imm_iff hsd0R 1 (by decide)).mp hc
            exact hF6.val fun ⟨_, _, s0, hs01, _, hPs, _⟩ => by
              have := (hPs 0 (by omega)).2.1; omega
          · ftactic =>
            have hgt := (hxs_bv64_imm_slt_iff hsd0R 589824 (by decide)).mp hc
            exact hF6.val fun ⟨_, _, s0, _, hs02, hPs, _⟩ => by
              have := (hPs 0 (by omega)).2.1; omega
          · ftactic =>
            rename_i _ _ hs01c
            have hs01 : 1 ≤ scale0 := hxs_bv64_slt_imm_false hsd0R 1 (by decide) hs01c
            have hs02 : scale0 ≤ 589824 := hxs_bv64_imm_slt_false hsd0R 589824 (by decide) hc
            floop_inv
              (inv := fun (gxlo, gxhi, gylo, gyhi, gzlo, gzhi, qBv, ()) ml =>
               ml = m ∧ qBv.toNat ≤ ps.length ∧
               (∀ (i : Nat), i < qBv.toNat → ∀ (hi : i < ps.length),
                HxsPatchAabbValid (ps[i]'hi) scale0) ∧
               (∀ (i : Nat), i + 1 < qBv.toNat → ∀ (hi : i + 1 < ps.length),
                (ps[i]'(by omega)).zStart48 < (ps[i + 1]'hi).zStart48 ∧
                HxsSeamEq (ps[i]'(by omega)) (ps[i + 1]'hi)) ∧
               (∀ (i : Nat), i + 4 < qBv.toNat → ∀ (hi : i + 4 < ps.length),
                (ps[i]'(by omega)).zMax48 < (ps[i + 4]'hi).zMin48) ∧
               (0 < qBv.toNat →
                let gb := hxsGlobalAabb (ps.take qBv.toNat)
                hxsInI64 gb.xmin ∧ hxsInI64 gb.xmax ∧ hxsInI64 gb.ymin ∧
                hxsInI64 gb.ymax ∧ hxsInI64 gb.zmin ∧ hxsInI64 gb.zmax ∧
                gxlo = BitVec.ofInt 64 gb.xmin ∧ gxhi = BitVec.ofInt 64 gb.xmax ∧
                gylo = BitVec.ofInt 64 gb.ymin ∧ gyhi = BitVec.ofInt 64 gb.ymax ∧
                gzlo = BitVec.ofInt 64 gb.zmin ∧ gzhi = BitVec.ofInt 64 gb.zmax))
              (μ := fun (_, _, _, _, _, _, qBv, ()) => ps.length - qBv.toNat)
            · fjump
              exact ⟨rfl, by simp, fun _ hi _ => by simp at hi, fun _ hi _ => by simp at hi,
               fun _ hi _ => by simp at hi, fun h => by simp at h⟩
            rename_i hIH hQLe hPsOk hSeamsOk hGapsOk hBoxOk
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hqLt : qBv.toNat < ps.length := by
                 rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
                let q := qBv.toNat
                have h480q : qBv * 480#64 = BitVec.ofNat 64 (480 * q) := by
                 apply BitVec.eq_of_toNat_eq; simp [q]; omega
                have hpqRo := hArrM.2 q hqLt
                apply wp_call_of_spec; apply hChkAabb
                dsimp only [vals, Arg.val, hxsCheckPatchAabbSpec]
                refine ⟨ps[q]'hqLt, scale0, by
                 rw [show (480 : BitVec 64) = 480#64 from rfl, h480q]; exact hpqRo, hs01, hs02, rfl,
                 fun rcA hIA => ?_⟩
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                   exact hF6.val fun ⟨_, _, s0, _, _, hPs, _⟩ => by
                    have hEq0 : s0 = scale0 := (hPs 0 (by omega)).2.1.symm
                    subst hEq0; exact hc (hIA.mpr (hPs q hqLt))
                 · ftactic =>
                   have hCurAabb : HxsPatchAabbValid (ps[q]'hqLt) scale0 := hIA.mp hc
                   rcases hpqRo with ⟨_, _, hzsR, hzmR, hzxR, _, _,
                    ⟨pxloR, pxhiR, pyloR, pyhiR, pzloR, pzhiR, _,
                     lpxlo, lpxhi, lpylo, lpyhi, lpzlo, lpzhi, _⟩,
                    _, lzs, lzm, _, _⟩
                   let nextBox := hxsGlobalAabb (ps.take (q + 1))
                   apply wp_join_state (α := Unit)
                    (proj := fun _ =>
                     (BitVec.ofInt 64 nextBox.xmin, BitVec.ofInt 64 nextBox.xmax,
                      BitVec.ofInt 64 nextBox.ymin, BitVec.ofInt 64 nextBox.ymax,
                      BitVec.ofInt 64 nextBox.zmin, BitVec.ofInt 64 nextBox.zmax, ()))
                    (Inv := fun _ ml => ml = m ∧
                     hxsInI64 nextBox.xmin ∧ hxsInI64 nextBox.xmax ∧
                     hxsInI64 nextBox.ymin ∧ hxsInI64 nextBox.ymax ∧
                     hxsInI64 nextBox.zmin ∧ hxsInI64 nextBox.zmax ∧
                     (0 < q →
                      (ps[q - 1]'(by omega)).zStart48 < (ps[q]'hqLt).zStart48 ∧
                      HxsSeamEq (ps[q - 1]'(by omega)) (ps[q]'hqLt)) ∧
                     (4 ≤ q →
                      (ps[q - 4]'(by omega)).zMax48 < (ps[q]'hqLt).zMin48))
                   · rintro _ _ _ ⟨rfl, hx0R, hx1R, hy0R, hy1R, hz0R, hz1R, hSmCur, hGpCur⟩
                     sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hNext : (qBv + 1#64).toNat = q + 1 := by
                         rw [BitVec.toNat_add,
                          show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                        rw [show (1 : BitVec 64) = 1#64 from rfl, hNext]; omega
                      · ftactic =>
                        have hNext : (qBv + 1#64).toNat = q + 1 := by
                         rw [BitVec.toNat_add,
                          show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                        rw [show (1 : BitVec 64) = 1#64 from rfl, hNext]
                        refine ⟨rfl, by omega,
                         fun i hi hiL => ?_, fun i hi hiL => ?_,
                         fun i hi hiL => ?_, fun _ =>
                          ⟨hx0R, hx1R, hy0R, hy1R, hz0R, hz1R,
                           rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
                        · by_cases heqi : i = q
                          · subst heqi; exact hCurAabb
                          · exact hPsOk i (by omega) hiL
                        · by_cases heqi : i = q - 1
                          · subst heqi
                            have hq1 : q - 1 + 1 = q := by omega
                            have hqPos : 0 < q := by omega
                            have hC := hSmCur hqPos
                            simp only [hq1]; exact hC
                          · exact hSeamsOk i (by omega) hiL
                        · by_cases heqi : i = q - 4
                          · subst heqi
                            have hq4 : q - 4 + 4 = q := by omega
                            have hq4L : 4 ≤ q := by omega
                            have hC := hGpCur hq4L
                            simp only [hq4]; exact hC
                          · exact hGapsOk i (by omega) hiL
                   · intro Jq hJq
                     by_cases hq0 : q = 0
                     · have hqBv0 : qBv = 0#64 := BitVec.eq_of_toNat_eq hq0
                       have htake1 : nextBox = (ps[0]'(by omega)).aabb := by
                        dsimp only [nextBox]
                        rw [hq0]
                        cases ps with | nil => simp at hqLt | cons p0 _ => rfl
                       have h0q : BitVec.ofNat 64 (480 * q) = 0#64 := by rw [hq0]
                       rw [h0q, BitVec.add_zero] at lpxlo lpxhi lpylo lpyhi lpzlo lpzhi
                       rw [show (384#64 : BitVec 64) = 384 from rfl] at lpxlo
                       rw [BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 8#64 = 392 from rfl] at lpxhi
                       rw [BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 16#64 = 400 from rfl] at lpylo
                       rw [BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 24#64 = 408 from rfl] at lpyhi
                       rw [BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 32#64 = 416 from rfl] at lpzlo
                       rw [BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 40#64 = 424 from rfl] at lpzhi
                       clear hMem hRo hHold hIH hPsOk hSeamsOk hGapsOk hBoxOk hCurAabb hQLe hsd0R
                         lsd0
                        hs01 hs02 hChkAabb hp0Ro hPNe hONe hArrM hF6 hChkSeam lzs lzm hzsR hzmR hzxR
                        h480q
                       subst hqBv0
                       sym =>
                        fsteps_nogrp
                        ftactic =>
                         apply hxs_wp_load64 (by simpa only [show (0#64 : BitVec 64) * 480 =
                           0#64 from rfl, BitVec.add_zero] using lpxlo)
                        fsteps_nogrp
                        ftactic =>
                         apply hxs_wp_load64 (by simpa only [show (0#64 : BitVec 64) * 480 =
                           0#64 from rfl, BitVec.add_zero] using lpxhi)
                        fsteps_nogrp
                        ftactic =>
                         apply hxs_wp_load64 (by simpa only [show (0#64 : BitVec 64) * 480 =
                           0#64 from rfl, BitVec.add_zero] using lpylo)
                        fsteps_nogrp
                        ftactic =>
                         apply hxs_wp_load64 (by simpa only [show (0#64 : BitVec 64) * 480 =
                           0#64 from rfl, BitVec.add_zero] using lpyhi)
                        fsteps_nogrp
                        ftactic =>
                         apply hxs_wp_load64 (by simpa only [show (0#64 : BitVec 64) * 480 =
                           0#64 from rfl, BitVec.add_zero] using lpzlo)
                        fsteps_nogrp
                        ftactic =>
                         apply hxs_wp_load64 (by simpa only [show (0#64 : BitVec 64) * 480 =
                           0#64 from rfl, BitVec.add_zero] using lpzhi)
                        fsteps_nogrp
                        ftactic =>
                         have hJq' := hJq () m ⟨rfl,
                          by rw [htake1]; exact pxloR, by rw [htake1]; exact pxhiR,
                          by rw [htake1]; exact pyloR, by rw [htake1]; exact pyhiR,
                          by rw [htake1]; exact pzloR, by rw [htake1]; exact pzhiR,
                          fun h => by omega, fun h => by omega⟩
                         rw [htake1] at hJq'; exact hJq'
                     · have hqPos : 0 < q := Nat.pos_of_ne_zero hq0
                       have hqBvNe : qBv ≠ 0#64 := fun h => hq0 (congrArg BitVec.toNat h)
                       have hBoxCur := hBoxOk hqPos
                       have hmbEq : nextBox =
                        hxsMergeBox (hxsGlobalAabb (ps.take q)) (ps[q]'hqLt).aabb :=
                        hxs_globalAabb_take_step hqPos hqLt
                       generalize hgb : hxsGlobalAabb (ps.take q) = gbV at hBoxCur hmbEq
                       generalize hpb : (ps[q]'hqLt).aabb = pbV
                         at hmbEq pxloR pxhiR pyloR pyhiR pzloR pzhiR
                            lpxlo lpxhi lpylo lpyhi lpzlo lpzhi
                       rcases gbV with ⟨gx0, gx1, gy0, gy1, gz0, gz1, gsd⟩
                       rcases pbV with ⟨px0, px1, py0, py1, pz0, pz1, psd⟩
                       rcases hBoxCur with ⟨gxloR, gxhiR, gyloR, gyhiR, gzloR, gzhiR,
                        rfl, rfl, rfl, rfl, rfl, rfl⟩
                       have hmbR : hxsInI64 nextBox.xmin ∧ hxsInI64 nextBox.xmax ∧
                        hxsInI64 nextBox.ymin ∧ hxsInI64 nextBox.ymax ∧
                        hxsInI64 nextBox.zmin ∧ hxsInI64 nextBox.zmax := by
                        rw [hmbEq]; dsimp only [hxsMergeBox]
                        exact ⟨by split <;> assumption, by split <;> assumption,
                         by split <;> assumption, by split <;> assumption,
                         by split <;> assumption, by split <;> assumption⟩
                       have h480p : (qBv - 1#64) * 480#64 = BitVec.ofNat 64 (480 * (q - 1)) :=
                        hxs_asm_sub_mul480 (c := 1) (by omega) (by omega)
                       have hpPrevRo := hArrM.2 (q - 1) (by omega)
                       have hpPrevRo' : HxsThreadPatchRoAt (psPtr +
                        (qBv - 1) * 480) (ps[q - 1]'(by omega)) m := by
                        rw [show (1 : BitVec 64) = 1#64 from rfl,
                         show (480 : BitVec 64) = 480#64 from rfl, h480p]
                        exact hpPrevRo
                       have hpqRo' : HxsThreadPatchRoAt (psPtr + qBv * 480) (ps[q]'hqLt) m := by
                        rw [show (480 : BitVec 64) = 480#64 from rfl, h480q]
                        exact hArrM.2 q hqLt
                       have hzsPrevR := hpPrevRo.2.2.1
                       have lzsPrev := hpPrevRo.2.2.2.2.2.2.2.2.2.1
                       rw [← h480p] at lzsPrev
                       rw [← h480q] at lpxlo lpxhi lpylo lpyhi lpzlo lpzhi lzs lzm
                       rw [show (480#64 : BitVec 64) = 480 from rfl,
                        show (1#64 : BitVec 64) = 1 from rfl,
                        show (448#64 : BitVec 64) = 448 from rfl] at lzsPrev
                       rw [show (480#64 : BitVec 64) = 480 from rfl,
                        show (448#64 : BitVec 64) = 448 from rfl] at lzs
                       rw [show (480#64 : BitVec 64) = 480 from rfl,
                        show (456#64 : BitVec 64) = 456 from rfl] at lzm
                       have lpxlo' : loadVal m i64 (psPtr + qBv * 480 + 384) =
                        some (BitVec.ofInt 64 px0) := by
                        simpa [show (480 : BitVec 64) = 480#64 from rfl,
                          BitVec.add_assoc] using lpxlo
                       have lpxhi' : loadVal m i64 (psPtr + qBv * 480 + 392) =
                        some (BitVec.ofInt 64 px1) := by
                        simpa [show (480 : BitVec 64) = 480#64 from rfl, BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 8#64 = 392#64 from rfl] using lpxhi
                       have lpylo' : loadVal m i64 (psPtr + qBv * 480 + 400) =
                        some (BitVec.ofInt 64 py0) := by
                        simpa [show (480 : BitVec 64) = 480#64 from rfl, BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 16#64 = 400#64 from rfl] using lpylo
                       have lpyhi' : loadVal m i64 (psPtr + qBv * 480 + 408) =
                        some (BitVec.ofInt 64 py1) := by
                        simpa [show (480 : BitVec 64) = 480#64 from rfl, BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 24#64 = 408#64 from rfl] using lpyhi
                       have lpzlo' : loadVal m i64 (psPtr + qBv * 480 + 416) =
                        some (BitVec.ofInt 64 pz0) := by
                        simpa [show (480 : BitVec 64) = 480#64 from rfl, BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 32#64 = 416#64 from rfl] using lpzlo
                       have lpzhi' : loadVal m i64 (psPtr + qBv * 480 + 424) =
                        some (BitVec.ofInt 64 pz1) := by
                        simpa [show (480 : BitVec 64) = 480#64 from rfl, BitVec.add_assoc,
                         show (384#64 : BitVec 64) + 40#64 = 424#64 from rfl] using lpzhi
                       clear hMem hRo hHold hIH hPsOk hSeamsOk hGapsOk hBoxOk hCurAabb hQLe hsd0R
                       clear lsd0 hs01 hs02 hChkAabb hp0Ro hPNe hONe lpxlo lpxhi lpylo lpyhi lpzlo
                       clear lpzhi hgb hpb hc hIA rcA h480p h480q hpPrevRo hq0
                       rw [wp.eq_def]
                       dsimp only [Op.wp, vals, Arg.val, OpCode.wp, liftCmp, CmpOp.evalBits]
                       rw [wp.eq_def]
                       dsimp only [Arg.val]
                       refine ⟨fun h => absurd (beq_iff_eq.mp h) hqBvNe, fun _ => ?_⟩
                       clear hqBvNe
                       apply hxs_asm_min_if_wp gxloR pxloR lpxlo'
                       apply hxs_asm_max_if_wp gxhiR pxhiR lpxhi'
                       apply hxs_asm_min_if_wp gyloR pyloR lpylo'
                       apply hxs_asm_max_if_wp gyhiR pyhiR lpyhi'
                       apply hxs_asm_min_if_wp gzloR pzloR lpzlo'
                       apply hxs_asm_max_if_wp gzhiR pzhiR lpzhi'
                       clear gxloR gxhiR gyloR gyhiR gzloR gzhiR pxloR pxhiR pyloR pyhiR pzloR pzhiR
                        lpxlo' lpxhi' lpylo' lpyhi' lpzlo' lpzhi'
                       sym =>
                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lzs
                        fsteps_nogrp; ftactic => apply hxs_wp_load64 lzsPrev
                        fsteps_nogrp
                        · ftactic =>
                          have hle := (hxs_bv64_sle_iff hzsR hzsPrevR).mp hc
                          exact hF6.val fun ⟨_, _, _, _, _, _, hSm, _⟩ => by
                           have h1 := (hSm (q - 1) (by omega)).1
                           have hidx : q - 1 + 1 = q := by omega
                           simp only [hidx] at h1; omega
                        · ftactic =>
                          have hMono : (ps[q - 1]'(by omega)).zStart48 <
                           (ps[q]'hqLt).zStart48 :=
                           (hxs_bv64_sle_false_iff hzsR hzsPrevR).mp hc
                          apply wp_call_of_spec; apply hChkSeam
                          dsimp only [vals, Arg.val, hxsCheckSeamSpec]
                          refine ⟨ps[q - 1]'(by omega), ps[q]'hqLt, hpPrevRo', hpqRo',
                           fun rcS hIS => ?_⟩
                          sym =>
                           fsteps_nogrp
                           · ftactic =>
                             exact hF6.val fun ⟨_, _, _, _, _, _, hSm, _⟩ => by
                              have h1 := (hSm (q - 1) (by omega)).2
                              have hidx : q - 1 + 1 = q := by omega
                              simp only [hidx] at h1
                              exact hc (hIS.mpr h1)
                           · ftactic =>
                             have hSeamCur : HxsSeamEq (ps[q - 1]'(by omega))
                              (ps[q]'hqLt) := hIS.mp hc
                             apply wp_join_state0 (α := Unit)
                              (Inv := fun _ ml => m = ml ∧
                               (4 ≤ q →
                                (ps[q - 4]'(by omega)).zMax48 <
                                 (ps[q]'hqLt).zMin48))
                             · rintro _ _ _ ⟨rfl, hGapCur⟩
                               simp only [Blocks.get]
                               sym =>
                                fsteps_nogrp
                                ftactic =>
                                 have hJq' := hJq () m ⟨rfl,
                                  hmbR.1, hmbR.2.1, hmbR.2.2.1,
                                  hmbR.2.2.2.1, hmbR.2.2.2.2.1, hmbR.2.2.2.2.2,
                                  fun _ => ⟨hMono, hSeamCur⟩, hGapCur⟩
                                 rw [hmbEq] at hJq'
                                 simpa only [hxsMergeBox] using hJq'
                             · intro Jg hJg
                               sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hq4 : 4 ≤ q := by
                                   have : (4 : BitVec 64).toNat = 4 := rfl; omega
                                  have h480m4 : (qBv - 4#64) * 480#64 =
                                   BitVec.ofNat 64 (480 * (q - 4)) :=
                                   hxs_asm_sub_mul480 (c := 4) (by omega) (by omega)
                                  have hp4Ro := hArrM.2 (q - 4) (by omega)
                                  have hzx4R := hp4Ro.2.2.2.2.1
                                  have lzx4 := hp4Ro.2.2.2.2.2.2.2.2.2.2.2.1
                                  rw [← h480m4] at lzx4
                                  rw [show (480#64 : BitVec 64) = 480 from rfl,
                                   show (4#64 : BitVec 64) = 4 from rfl,
                                   show (464#64 : BitVec 64) = 464 from rfl] at lzx4
                                  clear h480m4 hp4Ro hIS hpPrevRo' hpqRo' hChkSeam hzsR hzsPrevR lzs
                                   lzsPrev hMono hSeamCur hmbEq hmbR hArrM
                                  sym =>
                                   fsteps_nogrp; ftactic => apply hxs_wp_load64 lzx4
                                   fsteps_nogrp; ftactic => apply hxs_wp_load64 lzm
                                   fsteps_nogrp
                                   · ftactic =>
                                     have hle := (hxs_bv64_sle_iff hzmR hzx4R).mp hc
                                     exact hF6.val fun ⟨_, _, _, _, _, _, _, hGp⟩ => by
                                      have h1 := hGp (q - 4) (by omega)
                                      have hidx : q - 4 + 4 = q := by omega
                                      simp only [hidx] at h1; omega
                                   · ftactic =>
                                     have hGap := (hxs_bv64_sle_false_iff hzmR hzx4R).mp hc
                                     exact hJg () m ⟨rfl, fun _ => hGap⟩
                                · ftactic =>
                                  have hlt4 : q < 4 := by
                                   have : (4 : BitVec 64).toNat = 4 := rfl; omega
                                  exact hJg () m ⟨rfl, fun h => by omega⟩
              · ftactic =>
                have hqEq : qBv.toNat = ps.length := by
                 rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                have hAsmOk : HxsAssemblyValid ps :=
                 ⟨hLen1, hLen128, scale0, hs01, hs02,
                  fun i hi => hPsOk i (by omega) hi,
                  fun i hi => hSeamsOk i (by omega) hi,
                  fun i hi => hGapsOk i (by omega) hi⟩
                obtain ⟨gxloR, gxhiR, gyloR, gyhiR, gzloR, gzhiR,
                 rfl, rfl, rfl, rfl, rfl, rfl⟩ := hBoxOk (by omega)
                have hTakeAll : ps.take qBv.toNat = ps := by
                 rw [hqEq]; exact List.take_length
                have hSdGlobal : (hxsGlobalAabb ps).scaleDen = scale0 :=
                 hxs_globalAabb_scaleDen hLen1
                obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, hSlots⟩ :=
                 hxs_word64Slots_unpack10 hMem
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  apply wp_join_state0 (α := Unit)
                   (Inv := fun _ m' =>
                    (HxsAssemblyCertAt outPtr (hxsEvalAssemblyCert ps) ⋆ R) m')
                  · intro _ _ m' hCertM
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      exact hHold.val 1#64 m' ⟨fun _ => hAsmOk, fun _ => rfl⟩
                       (fun _ => hCertM) (fun h => absurd rfl h)
                  · intro Jend hJend
                    rw [hTakeAll] at gxloR gxhiR gyloR gyhiR gzloR gzhiR
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                       rename_i mEnd hmEnd
                       have hgt4 : ps.length > 4 := by
                        rw [Nat.mod_eq_of_lt (by omega)] at hc
                        have : (4 : BitVec 64).toNat = 4 := rfl; omega
                       have hsub1 : BitVec.ofNat 64 ps.length - 1#64 =
                        BitVec.ofNat 64 (ps.length - 1) := by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
                       have hsub4 : BitVec.ofNat 64 ps.length - 4#64 =
                        BitVec.ofNat 64 (ps.length - 4) := by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
                       rw [hTakeAll, hsub1, hsub4] at hmEnd
                       exact hJend () mEnd (hxs_asm_mkCert hLen1 hLen128 hs01 hs02 hSdGlobal
                        gxloR gxhiR gyloR gyhiR gzloR gzhiR
                        (by rw [ite_eq_left hgt4]; fperm hmEnd))
                     · ftactic =>
                       rename_i mEnd hmEnd
                       have hle4 : ¬ ps.length > 4 := by
                        rw [Nat.mod_eq_of_lt (by omega)] at hc
                        have : (4 : BitVec 64).toNat = 4 := rfl; omega
                       have hsub1 : BitVec.ofNat 64 ps.length - 1#64 =
                        BitVec.ofNat 64 (ps.length - 1) := by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
                       rw [hTakeAll, hsub1] at hmEnd
                       exact hJend () mEnd (hxs_asm_mkCert hLen1 hLen128 hs01 hs02 hSdGlobal
                        gxloR gxhiR gyloR gyhiR gzloR gzhiR
                        (by
                          rw [ite_eq_right hle4, show BitVec.ofNat 64 0 = 0#64 from rfl]
                          fperm hmEnd))

#assert_std3 hxs_sweep_thread_patch_wp
#assert_std3 hxs_twist_extrude_patch_wp
#assert_std3 hxs_eval_helix_aabb_and_seams_wp

end LeanQbe.T.Examples.BRep.Proofs
