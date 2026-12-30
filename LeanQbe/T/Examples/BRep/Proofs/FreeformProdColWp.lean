/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.FreeformProd
public import LeanQbe.T.Examples.BRep.Spec.FreeformProd
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdMath
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 Patch AABB & Column Producer WP Proofs (`BRep/Proofs/FreeformProdColWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) WP proofs for functions
`8`–`10` of `BRep/Src/FreeformProd.lean`:
8. `brep_ffp_compute_patch_aabb_wp`
9. `brep_ffp_write_loft_col_wp`
10. `brep_ffp_write_pipe_col_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.FreeformProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Array Update & Frame Read-Only Lifting Helpers -/

public theorem ffp_ratPt3ArrayAt_split_at (p : BitVec 64) (qs : List FfpRatPt3)
    {k : Nat} (hk : k < qs.length) :
    FfpRatPt3ArrayAt p qs =
      (FfpRatPt3At (p + BitVec.ofNat 64 (32 * k)) (qs[k]'hk) ⋆
       FfpRatPt3ArrayAt p (qs.take k) ⋆
       FfpRatPt3ArrayAt (p + BitVec.ofNat 64 (32 * (k + 1))) (qs.drop (k + 1))) := by
  induction qs generalizing p k with
  | nil => simp at hk
  | cons q rest ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero, List.take_zero,
        List.drop_succ_cons, List.drop_zero, FfpRatPt3ArrayAt, sep_emp, Nat.zero_add, Nat.mul_one]
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons, FfpRatPt3ArrayAt]
      rw [ih (p + 32#64) hk']
      have ha1 : p + 32#64 + BitVec.ofNat 64 (32 * k') = p + BitVec.ofNat 64 (32 * (k' + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      have ha2 : p + 32#64 + BitVec.ofNat 64 (32 * (k' + 1)) =
          p + BitVec.ofNat 64 (32 * (k' + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [ha1, ha2]; sep_perm!

public theorem ffp_ratPt3ArrayAt_store_at {p : BitVec 64} {qs : List FfpRatPt3}
    {k : Nat} (hk : k < qs.length) (qNew : FfpRatPt3) (hI : FfpRatPt3InI64 qNew)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FfpRatPt3ArrayAt p qs ⋆ R) m) :
    let base := p + BitVec.ofNat 64 (32 * k)
    let m1 := storeMem m i64 base (BitVec.ofInt 64 qNew.wx)
    let m2 := storeMem m1 i64 (base + 8#64) (BitVec.ofInt 64 qNew.wy)
    let m3 := storeMem m2 i64 (base + 16#64) (BitVec.ofInt 64 qNew.wz)
    let m4 := storeMem m3 i64 (base + 24#64) (BitVec.ofInt 64 qNew.w)
    storeOk m i64 base ∧ storeOk m1 i64 (base + 8#64) ∧
    storeOk m2 i64 (base + 16#64) ∧ storeOk m3 i64 (base + 24#64) ∧
    (FfpRatPt3ArrayAt p (qs.set k qNew) ⋆ R) m4 := by
  intro base m1 m2 m3 m4
  rw [ffp_ratPt3ArrayAt_split_at p qs hk] at hm
  obtain ⟨mPt, mRest, hu, hdj, ⟨_, harr⟩, hRest⟩ := sep_iff.mp (by
    fperm hm : (FfpRatPt3At base (qs[k]'hk) ⋆ (FfpRatPt3ArrayAt p (qs.take k) ⋆
      FfpRatPt3ArrayAt (p + BitVec.ofNat 64 (32 * (k + 1))) (qs.drop (k + 1)) ⋆ R)) m)
  rw [ffp_array64_four_eq] at harr
  have hInit : ((cell64 base _ ⋆ cell64 (base + 8#64) _ ⋆ cell64 (base + 16#64) _ ⋆
      cell64 (base + 24#64) _) ⋆ Eq mRest) m := sep_iff.mpr ⟨mPt, mRest, hu, hdj, harr, rfl⟩
  obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofInt 64 qNew.wx) (fperm% hInit : (cell64 base _ ⋆ _) m)
  obtain ⟨ok1, hm2⟩ := store_cell64 (BitVec.ofInt 64 qNew.wy) (fperm% hm1 : (cell64 (base +
    8#64) _ ⋆ _) m1)
  obtain ⟨ok2, hm3⟩ := store_cell64 (BitVec.ofInt 64 qNew.wz) (fperm% hm2 : (cell64 (base +
    16#64) _ ⋆ _) m2)
  obtain ⟨ok3, hm4⟩ := store_cell64 (BitVec.ofInt 64 qNew.w) (fperm% hm3 : (cell64 (base +
    24#64) _ ⋆ _) m3)
  refine ⟨ok0, ok1, ok2, ok3, ?_⟩
  obtain ⟨mN, mR', hu', hdj', hCells, hR'⟩ := sep_iff.mp (by
    fperm hm4 : ((cell64 base (BitVec.ofInt 64 qNew.wx) ⋆
      cell64 (base + 8#64) (BitVec.ofInt 64 qNew.wy) ⋆
      cell64 (base + 16#64) (BitVec.ofInt 64 qNew.wz) ⋆
      cell64 (base + 24#64) (BitVec.ofInt 64 qNew.w)) ⋆ Eq mRest) m4)
  have hPtN : FfpRatPt3At base qNew mN := ⟨hI, by rw [ffp_array64_four_eq]; exact hCells⟩
  have hRecomb : (FfpRatPt3At base qNew ⋆ FfpRatPt3ArrayAt p (qs.take k) ⋆
      FfpRatPt3ArrayAt (p + BitVec.ofNat 64 (32 * (k + 1))) (qs.drop (k + 1)) ⋆ R) m4 := by
    subst hR'
    have h1 := sep_iff.mpr ⟨mN, mRest, hu', hdj', hPtN, hRest⟩
    fperm h1
  have hkSet : k < (qs.set k qNew).length := by simp [hk]
  rw [ffp_ratPt3ArrayAt_split_at p (qs.set k qNew) hkSet]
  have hGet : (qs.set k qNew)[k]'hkSet = qNew := List.getElem_set_self hkSet
  have hTk : (qs.set k qNew).take k = qs.take k := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_take]
    have hik : k ≠ i := by simp only [List.length_take, List.length_set] at hi1; omega
    exact List.getElem_set_ne hik _
  have hDr : (qs.set k qNew).drop (k + 1) = qs.drop (k + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_drop]
    exact List.getElem_set_ne (show k ≠ k + 1 + i by omega) _
  rw [hGet, hTk, hDr]; exact hRecomb

public theorem ffp_box3At_store {p : BitVec 64} {b0 b1 : FfpBox3}
    (hI : FfpBox3InI64 b1) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FfpBox3At p b0 ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 b1.xmin)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 b1.xmax)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 b1.ymin)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 b1.ymax)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 b1.zmin)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofInt 64 b1.zmax)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 b1.scaleDen)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofInt 64 b1.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (FfpBox3At p b1 ⋆ R) m8 := by
  intro m1 m2 m3 m4 m5 m6 m7 m8
  obtain ⟨mB, mR, hu, hdj, ⟨_, harr⟩, hR⟩ := sep_iff.mp hm
  rw [ffp_array64_eight_eq] at harr
  have hInit : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆
      cell64 (p + 24#64) _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
      cell64 (p + 48#64) _ ⋆ cell64 (p + 56#64) _) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mB, mR, hu, hdj, harr, rfl⟩
  obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofInt 64 b1.xmin) (fperm% hInit : (cell64 p _ ⋆ _) m)
  obtain ⟨ok1, hm2⟩ := store_cell64 (BitVec.ofInt 64 b1.xmax) (fperm% hm1 : (cell64 (p + 8#64) _ ⋆
    _) m1)
  obtain ⟨ok2, hm3⟩ := store_cell64 (BitVec.ofInt 64 b1.ymin) (fperm% hm2 : (cell64 (p + 16#64) _ ⋆
    _) m2)
  obtain ⟨ok3, hm4⟩ := store_cell64 (BitVec.ofInt 64 b1.ymax) (fperm% hm3 : (cell64 (p + 24#64) _ ⋆
    _) m3)
  obtain ⟨ok4, hm5⟩ := store_cell64 (BitVec.ofInt 64 b1.zmin) (fperm% hm4 : (cell64 (p + 32#64) _ ⋆
    _) m4)
  obtain ⟨ok5, hm6⟩ := store_cell64 (BitVec.ofInt 64 b1.zmax) (fperm% hm5 : (cell64 (p + 40#64) _ ⋆
    _) m5)
  obtain ⟨ok6, hm7⟩ := store_cell64 (BitVec.ofInt 64 b1.scaleDen) (fperm% hm6 : (cell64 (p +
    48#64) _ ⋆ _) m6)
  obtain ⟨ok7, hm8⟩ := store_cell64 (BitVec.ofInt 64 b1.pad) (fperm% hm7 : (cell64 (p + 56#64) _ ⋆
    _) m7)
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
  obtain ⟨mN, mR', hu', hdj', hCells, hR'⟩ := sep_iff.mp (by
    fperm hm8 : ((cell64 p (BitVec.ofInt 64 b1.xmin) ⋆
      cell64 (p + 8#64) (BitVec.ofInt 64 b1.xmax) ⋆
      cell64 (p + 16#64) (BitVec.ofInt 64 b1.ymin) ⋆
      cell64 (p + 24#64) (BitVec.ofInt 64 b1.ymax) ⋆
      cell64 (p + 32#64) (BitVec.ofInt 64 b1.zmin) ⋆
      cell64 (p + 40#64) (BitVec.ofInt 64 b1.zmax) ⋆
      cell64 (p + 48#64) (BitVec.ofInt 64 b1.scaleDen) ⋆
      cell64 (p + 56#64) (BitVec.ofInt 64 b1.pad)) ⋆ Eq mR) m8)
  subst hR'
  exact sep_iff.mpr ⟨mN, mR, hu', hdj', ⟨hI, by rw [ffp_array64_eight_eq]; exact hCells⟩, hR⟩

public theorem ffp_loftInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p stPtr : BitVec 64} {mSt nPts du mode pad : Nat}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpLoftInRoAt p stPtr mSt nPts du mode pad mR) :
    FfpLoftInRoAt p stPtr mSt nPts du mode pad m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, l0, l1, l2, l3, l4, l5⟩
  exact ⟨h0, h1, h2, h3, h4, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5⟩

public theorem ffp_ratPt3RoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {qs : List FfpRatPt3}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpRatPt3RoArrayAt p qs mR) :
    FfpRatPt3RoArrayAt p qs m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hlen, hAt⟩
  refine ⟨hlen, fun i hi => ?_⟩
  rcases hAt i hi with ⟨hI, l0, l1, l2, l3⟩
  exact ⟨hI, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3⟩

public theorem ffp_pipeInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p frPtr prPtr : BitVec 64} {nf np du cd mode pad : Nat}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpPipeInRoAt p frPtr prPtr nf np du cd mode pad mR) :
    FfpPipeInRoAt p frPtr prPtr nf np du cd mode pad m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7⟩

public theorem ffp_frameRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {fs : List FfpFrame}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpFrameRoArrayAt p fs mR) :
    FfpFrameRoArrayAt p fs m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hlen, hAt⟩
  refine ⟨hlen, fun i hi => ?_⟩
  rcases hAt i hi with ⟨hI, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
  exact ⟨hI, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13⟩

public theorem ffp_ratPt2RoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {qs : List FfpRatPt2}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpRatPt2RoArrayAt p qs mR) :
    FfpRatPt2RoArrayAt p qs m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hlen, hAt⟩
  refine ⟨hlen, fun i hi => ?_⟩
  rcases hAt i hi with ⟨hI, l0, l1, l2, l3⟩
  exact ⟨hI, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3⟩

/-! ## 2. Straight-Line Loft & Pipe Column Producer WP Proofs (`9`–`10`) -/

private theorem ffp_getD_eq {α : Type} [Inhabited α] (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.getD i default = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem ffp_set4_eq_col_map {ctrl0 : List FfpRatPt3} (hlen : ctrl0.length = 16)
    {colU : Nat} (_hcol : colU ≤ 3) (q0 q1 q2 q3 : FfpRatPt3) (f : Nat → FfpRatPt3)
    (h0 : f 0 = q0) (h1 : f 1 = q1) (h2 : f 2 = q2) (h3 : f 3 = q3) :
    (((ctrl0.set (colU * 4) q0).set (colU * 4 + 1) q1).set (colU * 4 + 2) q2).set (colU * 4 +
      3) q3 =
      (List.range 16).map fun c =>
        if c / 4 = colU ∧ c % 4 ≤ 3 then f (c % 4) else ctrl0.getD c default := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hi16 : i < 16 := by simpa using hi2
  by_cases hq : i / 4 = colU
  · have hrem : i % 4 ≤ 3 := by omega
    rw [ite_eq_left ⟨hq, hrem⟩]
    rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with r | r | r | r
    · have hiE : colU * 4 = i := by omega
      rw [r, h0, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega)]
      subst hiE; exact List.getElem_set_self (by simp [hlen]; omega)
    · have hiE : colU * 4 + 1 = i := by omega
      rw [r, h1, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      subst hiE; exact List.getElem_set_self (by simp [hlen]; omega)
    · have hiE : colU * 4 + 2 = i := by omega
      rw [r, h2, List.getElem_set_ne (by omega)]
      subst hiE; exact List.getElem_set_self (by simp [hlen]; omega)
    have hiE : colU * 4 + 3 = i := by omega
    rw [r, h3]; subst hiE; exact List.getElem_set_self (by simp [hlen]; omega)
  rw [ite_eq_right (fun ⟨h, _⟩ => hq h)]
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    ffp_getD_eq _ (by omega)]

private theorem ffp_set2_eq_col_map {ctrl0 : List FfpRatPt3} (hlen : ctrl0.length = 16)
    {colU : Nat} (_hcol : colU ≤ 3) (q0 q1 : FfpRatPt3) (f : Nat → FfpRatPt3)
    (h0 : f 0 = q0) (h1 : f 1 = q1) :
    (ctrl0.set (colU * 4) q0).set (colU * 4 + 1) q1 =
      (List.range 16).map fun c =>
        if c / 4 = colU ∧ c % 4 ≤ 1 then f (c % 4) else ctrl0.getD c default := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hi16 : i < 16 := by simpa using hi2
  by_cases hcond : i / 4 = colU ∧ i % 4 ≤ 1
  · rw [ite_eq_left hcond]
    rcases (show i % 4 = 0 ∨ i % 4 = 1 by omega) with r | r
    · have hiE : colU * 4 = i := by omega
      rw [r, h0, List.getElem_set_ne (by omega)]
      subst hiE; exact List.getElem_set_self (by simp [hlen]; omega)
    have hiE : colU * 4 + 1 = i := by omega
    rw [r, h1]; subst hiE; exact List.getElem_set_self (by simp [hlen]; omega)
  rw [ite_eq_right hcond]
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    ffp_getD_eq _ (by omega)]

private theorem ffp_loftPt_inI64 {q : FfpRatPt3} (h : FfpLoftPtValid q) : FfpRatPt3InI64 q := by
  rcases h with ⟨hw, hx, hy, hz⟩
  unfold ffpInPosBound ffpLoftWeightMax at hw
  unfold ffpInBound ffpLoftCoordBound at hx hy hz
  unfold FfpRatPt3InI64 ffpInI64
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem ffp_catmullPt_inI64 {qm q0 q1 q2 : FfpRatPt3}
    (hm : FfpLoftPtValid qm) (h0 : FfpLoftPtValid q0)
    (h1 : FfpLoftPtValid q1) (h2 : FfpLoftPtValid q2) (j : Nat) :
    FfpRatPt3InI64 (ffpCatmullPt qm q0 q1 q2 j) := by
  rcases hm with ⟨wm, xm, ym, zm⟩; rcases h0 with ⟨w0, x0, y0, z0⟩
  rcases h1 with ⟨w1, x1, y1, z1⟩; rcases h2 with ⟨w2, x2, y2, z2⟩
  unfold ffpInPosBound ffpLoftWeightMax at wm w0 w1 w2
  unfold ffpInBound ffpLoftCoordBound at xm ym zm x0 y0 z0 x1 y1 z1 x2 y2 z2
  unfold ffpCatmullPt FfpRatPt3InI64 ffpInI64
  split
  · dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  split
  · dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  split
  · dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  dsimp only
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem ffp_pipeRingPt_bnd_local {fr : FfpFrame} {pr : FfpRatPt2}
    (hfr : FfpFrameOk fr) (hpr : FfpPipeProfPtValid pr) :
    let q := ffpPipeRingPt fr pr
    1 ≤ q.w ∧ q.w ≤ 16384 ∧
    -(2 ^ 25 : Int) ≤ q.wx ∧ q.wx ≤ (2 ^ 25 : Int) ∧
    -(2 ^ 25 : Int) ≤ q.wy ∧ q.wy ≤ (2 ^ 25 : Int) ∧
    -(2 ^ 25 : Int) ≤ q.wz ∧ q.wz ≤ (2 ^ 25 : Int) := by
  intro q
  have hs := hfr.1; have hox := hfr.2.1; have hoy := hfr.2.2.1; have hoz := hfr.2.2.2.1
  have hux := hfr.2.2.2.2.1; have huy := hfr.2.2.2.2.2.1; have huz := hfr.2.2.2.2.2.2.1
  have hvx := hfr.2.2.2.2.2.2.2.1; have hvy := hfr.2.2.2.2.2.2.2.2.1; have hvz :=
    hfr.2.2.2.2.2.2.2.2.2.1
  rcases hpr with ⟨hpw, hpu, hpv⟩
  unfold ffpInPosBound ffpAxisBound at hs
  unfold ffpInPosBound ffpProfWeightMax at hpw
  unfold ffpInBound ffpOriginBound at hox hoy hoz
  unfold ffpInBound ffpAxisBound at hux huy huz hvx hvy hvz
  unfold ffpInBound ffpProfCoordBound at hpu hpv
  have hMulB : ∀ (a b A B : Int), -A ≤ a ∧ a ≤ A → -B ≤ b ∧ b ≤ B → 0 ≤ A → 0 ≤ B →
      -(A * B) ≤ a * b ∧ a * b ≤ A * B := fun a b A B ha hb hA hB => by
    by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
    · have := Int.mul_le_mul ha.2 hb.2 hb0 hA; have := Int.mul_nonneg ha0 hb0
      have := Int.mul_nonneg hA hB; omega
    · have hnb : 0 ≤ -b := by omega
      have := Int.mul_le_mul ha.2 (show -b ≤ B by omega) hnb hA
      have := Int.mul_nonneg ha0 hnb; have := Int.mul_nonneg hA hB; rw [Int.mul_neg] at *; omega
    · have hna : 0 ≤ -a := by omega
      have := Int.mul_le_mul (show -a ≤ A by omega) hb.2 hb0 hA
      have := Int.mul_nonneg hna hb0; have := Int.mul_nonneg hA hB; rw [Int.neg_mul] at *; omega
    have hna : 0 ≤ -a := by omega
    have hnb : 0 ≤ -b := by omega
    have := Int.mul_le_mul (show -a ≤ A by omega) (show -b ≤ B by omega) hnb hA
    have := Int.mul_nonneg hna hnb; have := Int.mul_nonneg hA hB; rw [Int.neg_mul_neg] at *; omega
  have hw1 : 1 ≤ fr.s * pr.w := Int.mul_pos (by omega) (by omega)
  have hw2 : fr.s * pr.w ≤ 16384 := Int.mul_le_mul hs.2 hpw.2 (by omega) (by decide)
  have hwB : -(16384 : Int) ≤ fr.s * pr.w ∧ fr.s * pr.w ≤ 16384 := ⟨by omega, hw2⟩
  have h1 := hMulB _ _ 16384 1024 hwB hox (by decide) (by decide)
  have h2 := hMulB _ _ 16384 1024 hwB hoy (by decide) (by decide)
  have h3 := hMulB _ _ 16384 1024 hwB hoz (by decide) (by decide)
  have hu1 := hMulB _ _ 16384 256 hpu hux (by decide) (by decide)
  have hu2 := hMulB _ _ 16384 256 hpu huy (by decide) (by decide)
  have hu3 := hMulB _ _ 16384 256 hpu huz (by decide) (by decide)
  have hv1 := hMulB _ _ 16384 256 hpv hvx (by decide) (by decide)
  have hv2 := hMulB _ _ 16384 256 hpv hvy (by decide) (by decide)
  have hv3 := hMulB _ _ 16384 256 hpv hvz (by decide) (by decide)
  dsimp only [q, ffpPipeRingPt]
  have hwxB : -(2 ^ 25 : Int) ≤ fr.s * pr.w * fr.ox + pr.wu * fr.ux + pr.wv * fr.vx ∧
      fr.s * pr.w * fr.ox + pr.wu * fr.ux + pr.wv * fr.vx ≤ (2 ^ 25 : Int) := by
    exact ⟨by have := h1.1; have := hu1.1; have := hv1.1; omega,
           by have := h1.2; have := hu1.2; have := hv1.2; omega⟩
  have hwyB : -(2 ^ 25 : Int) ≤ fr.s * pr.w * fr.oy + pr.wu * fr.uy + pr.wv * fr.vy ∧
      fr.s * pr.w * fr.oy + pr.wu * fr.uy + pr.wv * fr.vy ≤ (2 ^ 25 : Int) := by
    exact ⟨by have := h2.1; have := hu2.1; have := hv2.1; omega,
           by have := h2.2; have := hu2.2; have := hv2.2; omega⟩
  have hwzB : -(2 ^ 25 : Int) ≤ fr.s * pr.w * fr.oz + pr.wu * fr.uz + pr.wv * fr.vz ∧
      fr.s * pr.w * fr.oz + pr.wu * fr.uz + pr.wv * fr.vz ≤ (2 ^ 25 : Int) := by
    exact ⟨by have := h3.1; have := hu3.1; have := hv3.1; omega,
           by have := h3.2; have := hu3.2; have := hv3.2; omega⟩
  exact ⟨hw1, hw2, hwxB.1, hwxB.2, hwyB.1, hwyB.2, hwzB.1, hwzB.2⟩

private theorem ffp_pipeRingPt_inI64 {fr : FfpFrame} {pr : FfpRatPt2}
    (hfr : FfpFrameOk fr) (hpr : FfpPipeProfPtValid pr) :
    FfpRatPt3InI64 (ffpPipeRingPt fr pr) := by
  have hb := ffp_pipeRingPt_bnd_local hfr hpr
  unfold FfpRatPt3InI64 ffpInI64
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem ffp_pipeCatmullPt_inI64 {fm f0 f1 f2 : FfpFrame} {pr : FfpRatPt2}
    (hfm : FfpFrameOk fm) (hf0 : FfpFrameOk f0) (hf1 : FfpFrameOk f1) (hf2 : FfpFrameOk f2)
    (hpr : FfpPipeProfPtValid pr) (j : Nat) :
    FfpRatPt3InI64 (ffpCatmullPt (ffpPipeRingPt fm pr) (ffpPipeRingPt f0 pr)
      (ffpPipeRingPt f1 pr) (ffpPipeRingPt f2 pr) j) := by
  have bm := ffp_pipeRingPt_bnd_local hfm hpr
  have b0 := ffp_pipeRingPt_bnd_local hf0 hpr
  have b1 := ffp_pipeRingPt_bnd_local hf1 hpr
  have b2 := ffp_pipeRingPt_bnd_local hf2 hpr
  unfold ffpCatmullPt FfpRatPt3InI64 ffpInI64
  split
  · dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  split
  · dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  split
  · dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  dsimp only
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

public theorem ffp_wp_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var a, Arg.var b, ()) } k) m := hk

public theorem ffp_wp_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var a, Arg.imm b, ()) } k) m := hk

public theorem ffp_wp_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var a, Arg.var b, ()) } k) m := hk

public theorem ffp_wp_sub_vi {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var a, Arg.imm b, ()) } k) m := hk

public theorem ffp_wp_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a, Arg.var b, ()) } k) m := hk

public theorem ffp_wp_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a, Arg.imm b, ()) } k) m := hk

public theorem ffp_wp_mul_iv {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.imm a, Arg.var b, ()) } k) m := hk

public theorem ffp_wp_call2_vv {Γ : Env} {f : Sym} {rs : List Ty} {S : Spec [i64, i64] [i64]}
    {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has f S)
    (hPre : S (a, b, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) f (Arg.var a, Arg.var b, ()) k) m :=
  wp_call_of_spec (as := [i64, i64]) (bs := [i64]) (Arg.var a, Arg.var b, ()) k (hHas _ _ _ _ hPre)

public theorem ffp_wp_call {Γ : Env} {f : Sym} {as bs rs : List Ty} {S : Spec as bs}
    {Q : Cont rs} {X : XPost} {m : Mem 64}
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    (hHas : Γ.Has f S)
    (hPre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  wp_call_of_spec args k (hHas _ _ _ _ hPre)

public theorem ffp_wp_add {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k) m := hk

public theorem ffp_wp_sub {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k) m := hk

public theorem ffp_wp_mul {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k) m := hk

public theorem ffp_wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p =>
              Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    ftactic => exact he hc

public theorem ffp_wp_jnz_slt {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.slt b.val = true → wp Γ Q X t m)
    (he : a.val.slt b.val = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p =>
              Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    ftactic => exact he hc

public theorem ffp_wp_jnz_ugt {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X t m)
    (he : ¬ b.val.toNat < a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p =>
              Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    ftactic => exact he hc

public theorem ffp_wp_jnz_ult {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : ¬ a.val.toNat < b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p =>
              Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    ftactic => exact he hc

public theorem ffp_wp_jnz_ne {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X t m) (he : a.val = b.val → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p =>
              Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    ftactic => exact he hc

public theorem ffp_wp_jnz_uge {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X t m)
    (he : ¬ b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p =>
              Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    ftactic => exact he hc

public theorem ffp_wp_jnz_ule {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat ≤ b.val.toNat → wp Γ Q X t m)
    (he : ¬ a.val.toNat ≤ b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p =>
              Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    ftactic => exact he hc

public theorem ffp_wp_jnz_sgt {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.slt a.val = true → wp Γ Q X t m)
    (he : b.val.slt a.val = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p =>
              Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    ftactic => exact he hc

public theorem ffp_wp_or {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.or i64, args := (a, b, ()) } k) m := hk

public theorem ffp_wp_store64_imm_at {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v v' a a' : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (ha : a = a') (hok : storeOk m i64 a')
    (hk : wp Γ Q X k (storeMem m i64 a' v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var a) k) m :=
  ⟨by rw [ha]; exact hok, by rw [ha, hv]; exact hk⟩

public theorem ffp_wp_load64_at {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a a' v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (ha : a = a') (h : loadVal m i64 a' = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m :=
  ⟨v, by rw [ha]; exact h, hk⟩

public theorem ffp_wp_store64_at {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v v' a a' : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (ha : a = a') (hok : storeOk m i64 a')
    (hk : wp Γ Q X k (storeMem m i64 a' v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m :=
  ⟨by rw [ha]; exact hok, by rw [ha, hv]; exact hk⟩

/-- Store one `FfpRatPt3` into `ctrl[k]` and hand an opaque post-memory `m'` to `hRest` (avoids
exponential `storeMem` term growth when chaining multiple point writes). -/
public theorem ffp_ratPt3ArrayAt_store_cont {p : BitVec 64} {qs : List FfpRatPt3}
    {k : Nat} (hk : k < qs.length) (qNew : FfpRatPt3) (hI : FfpRatPt3InI64 qNew)
    {R : Mem 64 → Prop} {m : Mem 64} {P : Mem 64 → Prop}
    (hm : (FfpRatPt3ArrayAt p qs ⋆ R) m)
    (hCont : ∀ (base : BitVec 64), base = p + BitVec.ofNat 64 (32 * k) →
      storeOk m i64 base →
      storeOk (storeMem m i64 base (BitVec.ofInt 64 qNew.wx)) i64 (base + 8#64) →
      storeOk (storeMem (storeMem m i64 base (BitVec.ofInt 64 qNew.wx)) i64 (base + 8#64)
        (BitVec.ofInt 64 qNew.wy)) i64 (base + 16#64) →
      storeOk (storeMem (storeMem (storeMem m i64 base (BitVec.ofInt 64 qNew.wx)) i64 (base + 8#64)
        (BitVec.ofInt 64 qNew.wy)) i64 (base + 16#64) (BitVec.ofInt 64 qNew.wz)) i64 (base +
          24#64) →
      ∀ (m4 : Mem 64), m4 =
        storeMem (storeMem (storeMem (storeMem m i64 base (BitVec.ofInt 64 qNew.wx))
        i64 (base + 8#64) (BitVec.ofInt 64 qNew.wy)) i64 (base + 16#64) (BitVec.ofInt 64 qNew.wz))
        i64 (base + 24#64) (BitVec.ofInt 64 qNew.w) →
      (FfpRatPt3ArrayAt p (qs.set k qNew) ⋆ R) m4 → P m) : P m := by
  obtain ⟨ok0, ok1, ok2, ok3, hm4⟩ := ffp_ratPt3ArrayAt_store_at hk qNew hI hm
  exact hCont _ rfl ok0 ok1 ok2 ok3 _ rfl hm4

/-- 9. WP proof for `brep_ffp_write_loft_col`. -/
public theorem brep_ffp_write_loft_col_wp (Γ : Env) :
    ∀ xs m Q X, brepFfpWriteLoftColSpec xs m Q X →
      Func.wp Γ brep_ffp_write_loft_col.body xs m Q X := by
  dsimp only [brep_ffp_write_loft_col]
  rintro ⟨pPtr, colU, inpPtr, kBv, ptIdxBv, ⟨⟩⟩ m Q X
    ⟨stPtr, stations, mSt, nPts, du, mode, pad, ctrl0, R,
     hcolLe, hm2, hmMax, hn3, hnMax, hModeLe, hkLt, hpiLt, hStLen, hStVal, hCtrlLen,
     hm, hRoR, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hInRo := ffp_loftInRoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hStRo := ffp_ratPt3RoArrayAt_frame hm (fun mR h => (hRoR mR h).2)
  have hMem : FfpHoldQ ((FfpRatPt3ArrayAt (pPtr + 256#64) ctrl0 ⋆ R) m) := ⟨hm⟩; clear hm
  rcases hInRo with ⟨hm64, hn64, hdu64, hmode64, hpad64, lstPtr, lm, ln, _, lmode, _⟩
  let k := kBv.toNat; let pi := ptIdxBv.toNat
  have hi0Lt : k * nPts + pi < stations.length := by
    rw [hStLen]
    have h1 : (k + 1) * nPts ≤ mSt * nPts := Nat.mul_le_mul_right nPts (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hi1Lt : (k + 1) * nPts + pi < stations.length := by
    rw [hStLen]
    have h1 : (k + 2) * nPts ≤ mSt * nPts := Nat.mul_le_mul_right nPts (by omega)
    rw [show k + 2 = (k + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul] at h1; omega
  let q0 := stations[k * nPts + pi]'hi0Lt
  let q1 := stations[(k + 1) * nPts + pi]'hi1Lt
  have hq0D : stations.getD (k * nPts + pi) default = q0 := ffp_getD_eq _ hi0Lt
  have hq1D : stations.getD ((k + 1) * nPts + pi) default = q1 := ffp_getD_eq _ hi1Lt
  have hq0V : FfpLoftPtValid q0 := hStVal q0 (List.getElem_mem hi0Lt)
  have hq1V : FfpLoftPtValid q1 := hStVal q1 (List.getElem_mem hi1Lt)
  rcases hStRo.2 (k * nPts + pi) hi0Lt with ⟨_, l0x, l0y, l0z, l0w⟩
  rcases hStRo.2 ((k + 1) * nPts + pi) hi1Lt with ⟨_, l1x, l1y, l1z, l1w⟩
  have hnB : nPts < 2 ^ 16 := by unfold ffpMaxLoopPts at hnMax; omega
  have hmB : mSt < 2 ^ 16 := by unfold ffpMaxStations at hmMax; omega
  have hMulBv : ∀ a : Nat, a < mSt →
      stPtr + (BitVec.ofNat 64 a * BitVec.ofNat 64 nPts + ptIdxBv) * 32 =
      stPtr + BitVec.ofNat 64 (32 * (a * nPts + pi)) := fun a ha => by
    congr 1; apply BitVec.eq_of_toNat_eq
    have ha64 : a < 2 ^ 64 := by omega
    have ha16 : a < 2 ^ 16 := by omega
    have hmul : a * nPts < 2 ^ 32 := by
      have := Nat.mul_lt_mul_of_lt_of_lt ha16 hnB; omega
    have hpiEq : ptIdxBv.toNat = pi := rfl
    have h32 : (32 : BitVec 64).toNat = 32 := rfl
    have hm1 : a * nPts % 2 ^ 64 = a * nPts := Nat.mod_eq_of_lt (by omega)
    have hm2 : (a * nPts + pi) % 2 ^ 64 = a * nPts + pi := Nat.mod_eq_of_lt (by omega)
    have hm3 : (a * nPts + pi) * 32 % 2 ^ 64 = (a * nPts + pi) * 32 := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul,
      ffp_bv64_ofNat_toNat ha64, ffp_bv64_ofNat_toNat hn64, hpiEq, h32,
      hm1, hm2, hm3, ffp_bv64_ofNat_toNat (by omega)]; omega
  have hBaseBv : ∀ j : Nat, j < 4 →
      pPtr + 256 + (colU * 4 + BitVec.ofNat 64 j) * 32 =
      pPtr + 256#64 + BitVec.ofNat 64 (32 * (colU.toNat * 4 + j)) := fun j hj => by
    have h256 : (256 : BitVec 64) = 256#64 := rfl
    rw [h256]; congr 1; apply BitVec.eq_of_toNat_eq
    have h4 : (4 : BitVec 64).toNat = 4 := rfl
    have h32 : (32 : BitVec 64).toNat = 32 := rfl
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, h4, h32,
      ffp_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega
  have hBase0 : pPtr + 256 + colU * 4 * 32 =
      pPtr + 256#64 + BitVec.ofNat 64 (32 * (colU.toNat * 4)) := by
    have := hBaseBv 0 (by decide); simpa using this
  have hI0Addr : stPtr + (kBv * BitVec.ofNat 64 nPts + ptIdxBv) * 32 =
      stPtr + BitVec.ofNat 64 (32 * (k * nPts + pi)) := by
    have := hMulBv k (by omega); rwa [BitVec.ofNat_toNat] at this
  have hI1Addr : stPtr + ((kBv + 1) * BitVec.ofNat 64 nPts + ptIdxBv) * 32 =
      stPtr + BitVec.ofNat 64 (32 * ((k + 1) * nPts + pi)) := by
    have hk1 : kBv + 1 = BitVec.ofNat 64 (k + 1) :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          ffp_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)])
    rw [hk1]; exact hMulBv (k + 1) hkLt
  have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c := fun _ _ _ h => congrArg (· + _) h
  dsimp only [Func.wp, brep_ffp_write_loft_col_body]
  apply ffp_wp_load64 lstPtr
  apply ffp_wp_add; apply ffp_wp_load64 lm
  apply ffp_wp_add; apply ffp_wp_load64 ln
  apply ffp_wp_add; apply ffp_wp_load64 lmode
  repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
  apply ffp_wp_load64_at hI0Addr l0x
  repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
  apply ffp_wp_load64_at (hOff _ _ 8#64 hI0Addr) l0y
  repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
  apply ffp_wp_load64_at (hOff _ _ 16#64 hI0Addr) l0z
  repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
  apply ffp_wp_load64_at (hOff _ _ 24#64 hI0Addr) l0w
  repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
  apply ffp_wp_load64_at hI1Addr l1x
  repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
  apply ffp_wp_load64_at (hOff _ _ 8#64 hI1Addr) l1y
  repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
  apply ffp_wp_load64_at (hOff _ _ 16#64 hI1Addr) l1z
  repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
  apply ffp_wp_load64_at (hOff _ _ 24#64 hI1Addr) l1w
  repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
  apply ffp_wp_jnz_eq
  · intro hc
    dsimp only [Arg.val] at hc
    have hMode0 : mode = ffpModeRuled := by
      have := congrArg BitVec.toNat hc; rw [ffp_bv64_ofNat_toNat hmode64] at this; exact this
    have hC0Lt : colU.toNat * 4 < ctrl0.length := by omega
    have hC1Lt : colU.toNat * 4 + 1 < (ctrl0.set (colU.toNat * 4) q0).length := by simp; omega
    have hEqL : (ctrl0.set (colU.toNat * 4) q0).set (colU.toNat * 4 + 1) q1 =
        (List.range 16).map fun c =>
          if c / 4 = colU.toNat ∧ c % 4 ≤ (if mode = ffpModeCubic then 3 else 1) then
            ffpLoftColEntry stations mSt nPts mode k pi (c % 4)
          else ctrl0.getD c default := by
      rw [hMode0]; simp only [ffpModeRuled, ffpModeCubic, Nat.reduceEqDiff, ↓reduceIte]
      exact ffp_set2_eq_col_map hCtrlLen hcolLe q0 q1
        (ffpLoftColEntry stations mSt nPts 0 k pi)
        (by unfold ffpLoftColEntry ffpModeRuled; dsimp only; simp only [↓reduceIte]; exact hq0D)
        (by unfold ffpLoftColEntry ffpModeRuled; dsimp only; simp only [Nat.reduceEqDiff,
          ↓reduceIte]; exact hq1D)
    have hB1 := hBaseBv 1 (by decide)
    apply ffp_ratPt3ArrayAt_store_cont hC0Lt q0 (ffp_loftPt_inI64 hq0V) hMem.val
    intro b0 hb0 ok0 ok1 ok2 ok3 m1 hm1Eq hm1
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hBase0.trans hb0.symm) ok0
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 8#64 (hBase0.trans hb0.symm)) ok1
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 16#64 (hBase0.trans hb0.symm)) ok2
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 24#64 (hBase0.trans hb0.symm)) ok3
    rw [← hm1Eq]
    apply ffp_ratPt3ArrayAt_store_cont hC1Lt q1 (ffp_loftPt_inI64 hq1V) hm1
    intro b1 hb1 ok4 ok5 ok6 ok7 m2 hm2Eq hm2'
    rw [hEqL] at hm2'
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hB1.trans hb1.symm) ok4
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 8#64 (hB1.trans hb1.symm)) ok5
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 16#64 (hB1.trans hb1.symm)) ok6
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 24#64 (hB1.trans hb1.symm)) ok7
    rw [← hm2Eq]
    exact hQ.val 1#64 m2 (Or.inl rfl) ⟨fun _ => Or.inl hMode0, fun _ => rfl⟩
      (fun _ => hm2') (fun h => absurd rfl h)
  intro hc
  have hMode1 : mode = ffpModeCubic := by
    have hne : mode ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
    unfold ffpModeCubic at hModeLe ⊢; omega
  let km := if 0 < k then k - 1 else 0
  let kp2 := if k + 2 < mSt then k + 2 else mSt - 1
  have hkmLt : km < mSt := by dsimp only [km]; split <;> omega
  have hkp2Lt : kp2 < mSt := by dsimp only [kp2]; split <;> omega
  have himLt : km * nPts + pi < stations.length := by
    rw [hStLen]
    have h1 : (km + 1) * nPts ≤ mSt * nPts := Nat.mul_le_mul_right nPts (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hi2Lt : kp2 * nPts + pi < stations.length := by
    rw [hStLen]
    have h1 : (kp2 + 1) * nPts ≤ mSt * nPts := Nat.mul_le_mul_right nPts (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  let qm := stations[km * nPts + pi]'himLt
  let q2 := stations[kp2 * nPts + pi]'hi2Lt
  have hqmD : stations.getD (km * nPts + pi) default = qm := ffp_getD_eq _ himLt
  have hq2D : stations.getD (kp2 * nPts + pi) default = q2 := ffp_getD_eq _ hi2Lt
  have hqmV : FfpLoftPtValid qm := hStVal qm (List.getElem_mem himLt)
  have hq2V : FfpLoftPtValid q2 := hStVal q2 (List.getElem_mem hi2Lt)
  rcases hStRo.2 (km * nPts + pi) himLt with ⟨_, lmx, lmy, lmz, lmw⟩
  rcases hStRo.2 (kp2 * nPts + pi) hi2Lt with ⟨_, l2x, l2y, l2z, l2w⟩
  apply wp_join_group (ts := [i64]) (P := fun (kmBv, ()) m1 => m = m1 ∧ kmBv = BitVec.ofNat 64 km)
  · rintro _ ⟨kmBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    apply ffp_wp_sub
    apply wp_join_group (ts := [i64]) (P
      := fun (kp2Bv, ()) m2 => m = m2 ∧ kp2Bv = BitVec.ofNat 64 kp2)
    · rintro _ ⟨kp2Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      have hImAddr := hMulBv km hkmLt
      have hI2Addr := hMulBv kp2 hkp2Lt
      let p0 := ffpCatmullPt qm q0 q1 q2 0
      let p1 := ffpCatmullPt qm q0 q1 q2 1
      let p2 := ffpCatmullPt qm q0 q1 q2 2
      let p3 := ffpCatmullPt qm q0 q1 q2 3
      have hp0I := ffp_catmullPt_inI64 hqmV hq0V hq1V hq2V 0
      have hp1I := ffp_catmullPt_inI64 hqmV hq0V hq1V hq2V 1
      have hp2I := ffp_catmullPt_inI64 hqmV hq0V hq1V hq2V 2
      have hp3I := ffp_catmullPt_inI64 hqmV hq0V hq1V hq2V 3
      have hc1wI : ffpInI64 (6 * q0.w + q1.w - qm.w) := hp1I.2.2.2
      have hc2wI : ffpInI64 (6 * q1.w + q0.w - q2.w) := hp2I.2.2.2
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at hImAddr lmx
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at (hOff _ _ 8#64 hImAddr) lmy
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at (hOff _ _ 16#64 hImAddr) lmz
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at (hOff _ _ 24#64 hImAddr) lmw
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at hI2Addr l2x
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at (hOff _ _ 8#64 hI2Addr) l2y
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at (hOff _ _ 16#64 hI2Addr) l2z
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at (hOff _ _ 24#64 hI2Addr) l2w
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      have h6I : (6 : BitVec 64) = BitVec.ofInt 64 6 := rfl
      have h1I : (1 : BitVec 64) = BitVec.ofInt 64 1 := rfl
      apply ffp_wp_jnz_slt
      · intro hc1
        dsimp only [Arg.val] at hc1
        have hlt : 6 * q0.w + q1.w - qm.w < 1 := by
          rw [h6I, h1I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub] at hc1
          exact (ffp_bv64_ofInt_slt_true_iff hc1wI ⟨by decide, by decide⟩).mp hc1
        have hBad : ¬ (mode = ffpModeRuled ∨
            (1 ≤ 6 * (stations.getD (k * nPts + pi) default).w +
                (stations.getD ((k + 1) * nPts + pi) default).w -
                (stations.getD (km * nPts + pi) default).w ∧
             1 ≤ 6 * (stations.getD ((k + 1) * nPts + pi) default).w +
                (stations.getD (k * nPts + pi) default).w -
                (stations.getD (kp2 * nPts + pi) default).w)) := by
          rw [hq0D, hq1D, hqmD, hq2D, hMode1]; unfold ffpModeRuled ffpModeCubic; omega
        exact hQ.val 6#64 m (Or.inr rfl) (ffp_fail6_iff hBad)
          (fun h => absurd h (by decide)) (fun _ => hMem.val)
      intro hc1Ok
      dsimp only [Arg.val] at hc1Ok
      apply ffp_wp_jnz_slt
      · intro hc2
        dsimp only [Arg.val] at hc2
        have hlt : 6 * q1.w + q0.w - q2.w < 1 := by
          rw [h6I, h1I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub] at hc2
          exact (ffp_bv64_ofInt_slt_true_iff hc2wI ⟨by decide, by decide⟩).mp hc2
        have hBad : ¬ (mode = ffpModeRuled ∨
            (1 ≤ 6 * (stations.getD (k * nPts + pi) default).w +
                (stations.getD ((k + 1) * nPts + pi) default).w -
                (stations.getD (km * nPts + pi) default).w ∧
             1 ≤ 6 * (stations.getD ((k + 1) * nPts + pi) default).w +
                (stations.getD (k * nPts + pi) default).w -
                (stations.getD (kp2 * nPts + pi) default).w)) := by
          rw [hq0D, hq1D, hqmD, hq2D, hMode1]; unfold ffpModeRuled ffpModeCubic; omega
        exact hQ.val 6#64 m (Or.inr rfl) (ffp_fail6_iff hBad)
          (fun h => absurd h (by decide)) (fun _ => hMem.val)
      intro hc2Ok
      dsimp only [Arg.val] at hc2Ok
      have hw1 : 1 ≤ 6 * q0.w + q1.w - qm.w := by
        rw [h6I, h1I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub] at hc1Ok
        exact (ffp_bv64_ofInt_slt_false_iff hc1wI ⟨by decide, by decide⟩).mp hc1Ok
      have hw2 : 1 ≤ 6 * q1.w + q0.w - q2.w := by
        rw [h6I, h1I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub] at hc2Ok
        exact (ffp_bv64_ofInt_slt_false_iff hc2wI ⟨by decide, by decide⟩).mp hc2Ok
      have hC0Lt : colU.toNat * 4 < ctrl0.length := by omega
      have hC1Lt : colU.toNat * 4 + 1 < (ctrl0.set (colU.toNat * 4) p0).length := by simp; omega
      have hC2Lt : colU.toNat * 4 + 2 < ((ctrl0.set (colU.toNat * 4) p0).set (colU.toNat * 4 +
        1) p1).length := by simp; omega
      have hC3Lt : colU.toNat * 4 + 3 < (((ctrl0.set (colU.toNat * 4) p0).set (colU.toNat * 4 +
        1) p1).set (colU.toNat * 4 + 2) p2).length := by simp; omega
      have hEqL : (((ctrl0.set (colU.toNat * 4) p0).set (colU.toNat * 4 + 1) p1).set
          (colU.toNat * 4 + 2) p2).set (colU.toNat * 4 + 3) p3 =
          (List.range 16).map fun c =>
            if c / 4 = colU.toNat ∧ c % 4 ≤ (if mode = ffpModeCubic then 3 else 1) then
              ffpLoftColEntry stations mSt nPts mode k pi (c % 4)
            else ctrl0.getD c default := by
        rw [hMode1]; simp only [↓reduceIte]
        exact ffp_set4_eq_col_map hCtrlLen hcolLe p0 p1 p2 p3
          (ffpLoftColEntry stations mSt nPts ffpModeCubic k pi)
          (by unfold ffpLoftColEntry ffpModeCubic ffpModeRuled; dsimp only; simp only
            [Nat.reduceEqDiff, ↓reduceIte]; rw [hq0D, hq1D, hqmD, hq2D])
          (by unfold ffpLoftColEntry ffpModeCubic ffpModeRuled; dsimp only; simp only
            [Nat.reduceEqDiff, ↓reduceIte]; rw [hq0D, hq1D, hqmD, hq2D])
          (by unfold ffpLoftColEntry ffpModeCubic ffpModeRuled; dsimp only; simp only
            [Nat.reduceEqDiff, ↓reduceIte]; rw [hq0D, hq1D, hqmD, hq2D])
          (by unfold ffpLoftColEntry ffpModeCubic ffpModeRuled; dsimp only; simp only
            [Nat.reduceEqDiff, ↓reduceIte]; rw [hq0D, hq1D, hqmD, hq2D])
      have hEqArith : ∀ (a b c : Int), (6 : BitVec 64) * BitVec.ofInt 64 a +
        BitVec.ofInt 64 b - BitVec.ofInt 64 c =
          BitVec.ofInt 64 (6 * a + b - c) := fun a b c => by
        rw [h6I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub]
      have hEq6 : ∀ a : Int, (6 : BitVec 64) * BitVec.ofInt 64 a = BitVec.ofInt 64 (6 * a)
        := fun a => by
        rw [h6I, ffp_bv64_ofInt_mul]
      have hB1 := hBaseBv 1 (by decide)
      have hB2 := hBaseBv 2 (by decide)
      have hB3 := hBaseBv 3 (by decide)
      apply ffp_ratPt3ArrayAt_store_cont hC0Lt p0 hp0I hMem.val
      intro b0 hb0 ok0 ok1 ok2 ok3 m1 hm1Eq hm1
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q0.wx) (hBase0.trans hb0.symm) ok0
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q0.wy) (hOff _ _ 8#64 (hBase0.trans hb0.symm)) ok1
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q0.wz) (hOff _ _ 16#64 (hBase0.trans hb0.symm)) ok2
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (show _ = BitVec.ofInt 64 p0.w from hEq6 q0.w)
        (hOff _ _ 24#64 (hBase0.trans hb0.symm)) ok3
      rw [← hm1Eq]
      apply ffp_ratPt3ArrayAt_store_cont hC1Lt p1 hp1I hm1
      intro b1 hb1 ok4 ok5 ok6 ok7 m2 hm2Eq hm2'
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q0.wx q1.wx qm.wx) (hB1.trans hb1.symm) ok4
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q0.wy q1.wy qm.wy) (hOff _ _ 8#64 (hB1.trans hb1.symm)) ok5
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q0.wz q1.wz qm.wz) (hOff _ _ 16#64 (hB1.trans hb1.symm)) ok6
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (show _ = BitVec.ofInt 64 p1.w from hEqArith q0.w q1.w qm.w)
        (hOff _ _ 24#64 (hB1.trans hb1.symm)) ok7
      rw [← hm2Eq]
      apply ffp_ratPt3ArrayAt_store_cont hC2Lt p2 hp2I hm2'
      intro b2 hb2 ok8 ok9 ok10 ok11 m3 hm3Eq hm3'
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q1.wx q0.wx q2.wx) (hB2.trans hb2.symm) ok8
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q1.wy q0.wy q2.wy) (hOff _ _ 8#64 (hB2.trans hb2.symm)) ok9
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q1.wz q0.wz q2.wz) (hOff _ _ 16#64 (hB2.trans hb2.symm))
        ok10
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (show _ = BitVec.ofInt 64 p2.w from hEqArith q1.w q0.w q2.w)
        (hOff _ _ 24#64 (hB2.trans hb2.symm)) ok11
      rw [← hm3Eq]
      apply ffp_ratPt3ArrayAt_store_cont hC3Lt p3 hp3I hm3'
      intro b3 hb3 ok12 ok13 ok14 ok15 m4 hm4Eq hm4'
      rw [hEqL] at hm4'
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q1.wx) (hB3.trans hb3.symm) ok12
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q1.wy) (hOff _ _ 8#64 (hB3.trans hb3.symm)) ok13
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q1.wz) (hOff _ _ 16#64 (hB3.trans hb3.symm)) ok14
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (show _ = BitVec.ofInt 64 p3.w from hEq6 q1.w)
        (hOff _ _ 24#64 (hB3.trans hb3.symm)) ok15
      rw [← hm4Eq]
      exact hQ.val 1#64 m4 (Or.inl rfl)
        ⟨fun _ => Or.inr (by rw [hq0D, hq1D, hqmD, hq2D]; exact ⟨hw1, hw2⟩), fun _ => rfl⟩
        (fun _ => hm4') (fun h => absurd rfl h)
    intro Jkp2 hJkp2
    apply ffp_wp_add
    apply ffp_wp_jnz_ult
    · intro hlt'
      dsimp only [Arg.val] at hlt'
      apply ffp_wp_add
      have hlt : k + 2 < mSt := by
        have h2 : (2 : BitVec 64).toNat = 2 := rfl
        rw [ffp_bv64_ofNat_toNat hm64, BitVec.toNat_add, h2,
          Nat.mod_eq_of_lt (by omega)] at hlt'; exact hlt'
      apply hJkp2 _ m
      refine ⟨rfl, ?_⟩
      dsimp only [kp2]; rw [ite_eq_left hlt]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, k]
    intro hnl'
    dsimp only [Arg.val] at hnl'
    have hnl : ¬ k + 2 < mSt := by
      have h2 : (2 : BitVec 64).toNat = 2 := rfl
      rw [ffp_bv64_ofNat_toNat hm64, BitVec.toNat_add, h2,
        Nat.mod_eq_of_lt (by omega)] at hnl'; exact hnl'
    apply hJkp2 _ m
    refine ⟨rfl, ?_⟩
    dsimp only [kp2]; rw [ite_eq_right hnl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  intro Jkm hJkm
  apply ffp_wp_jnz_ugt
  · intro hgt'
    dsimp only [Arg.val] at hgt'
    apply ffp_wp_sub
    have hgt : 0 < k := by
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0] at hgt'; exact hgt'
    apply hJkm _ m
    refine ⟨rfl, ?_⟩
    dsimp only [km]; rw [ite_eq_left hgt]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, k]; omega
  intro hng'
  dsimp only [Arg.val] at hng'
  have hng : ¬ 0 < k := by
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [h0] at hng'; exact hng'
  apply hJkm _ m
  refine ⟨rfl, ?_⟩
  dsimp only [km]; rw [ite_eq_right hng]; rfl

#assert_std3 brep_ffp_write_loft_col_wp

/-! ## 3. Pipe Column Producer WP Proof (`10`) -/

private theorem ffp_pipeStations_getElem (frames : List FfpFrame) (profile : List FfpRatPt2)
    {k pi : Nat} (hk : k < frames.length) (hpi : pi < profile.length) :
    (ffpPipeStations frames profile).getD (k * profile.length + pi) default =
      ffpPipeRingPt (frames[k]'hk) (profile[pi]'hpi) := by
  unfold ffpPipeStations
  induction frames generalizing k with
  | nil => simp at hk
  | cons f rest ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      have hlen : (profile.map fun pr => ffpPipeRingPt f pr).length = profile.length := by simp
      have hlt : pi < (profile.map (fun pr => ffpPipeRingPt f pr) ++
          rest.flatMap fun fr => profile.map fun pr => ffpPipeRingPt fr pr).length := by
        simp; omega
      rw [ffp_getD_eq _ hlt, List.getElem_append_left (by simp; exact hpi), List.getElem_map]
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (profile.map fun pr => ffpPipeRingPt f pr).length = profile.length := by simp
      have hidx : (k' + 1) * profile.length + pi =
          profile.length + (k' * profile.length + pi) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hlt' : k' * profile.length + pi <
          (rest.flatMap fun fr => profile.map fun pr => ffpPipeRingPt fr pr).length := by
        have hfl : ∀ fs : List FfpFrame,
            (fs.flatMap fun fr => profile.map fun pr => ffpPipeRingPt fr pr).length =
              fs.length * profile.length := fun fs => by
          induction fs with
          | nil => simp
          | cons _ rs ihr =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, ihr,
              List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        rw [hfl rest]
        have := Nat.mul_le_mul_right profile.length (show k' + 1 ≤ rest.length by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hlt : (k' + 1) * profile.length + pi <
          (profile.map (fun pr => ffpPipeRingPt f pr) ++
            rest.flatMap fun fr => profile.map fun pr => ffpPipeRingPt fr pr).length := by
        rw [List.length_append, hlen, hidx]; omega
      rw [ffp_getD_eq _ hlt, List.getElem_append_right (by rw [hlen, hidx]; omega)]
      have hsub : (k' + 1) * profile.length + pi -
          (profile.map fun pr => ffpPipeRingPt f pr).length = k' * profile.length + pi := by
        rw [hlen, hidx]; omega
      simp only [hsub, ← ffp_getD_eq _ hlt']
      exact ih hk'

private theorem ffp_mul_pos_ge1_iff {x pw : Int} (hpw : 1 ≤ pw) :
    1 ≤ x * pw ↔ 1 ≤ x := by
  constructor
  · intro h
    by_cases hx : 1 ≤ x
    · exact hx
    have hle : x ≤ 0 := by omega
    have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ pw)
    omega
  intro hx
  have := Int.mul_le_mul hx hpw (by decide) (by omega)
  omega

/-- 10. WP proof for `brep_ffp_write_pipe_col`. -/
private theorem ffp_pipe_ring_bv (f : FfpFrame) (pr : FfpRatPt2) :
    BitVec.ofInt 64 f.s * BitVec.ofInt 64 pr.w = BitVec.ofInt 64 (ffpPipeRingPt f pr).w ∧
    BitVec.ofInt 64 f.s * BitVec.ofInt 64 pr.w * BitVec.ofInt 64 f.ox +
      BitVec.ofInt 64 pr.wu * BitVec.ofInt 64 f.ux +
      BitVec.ofInt 64 pr.wv * BitVec.ofInt 64 f.vx = BitVec.ofInt 64 (ffpPipeRingPt f pr).wx ∧
    BitVec.ofInt 64 f.s * BitVec.ofInt 64 pr.w * BitVec.ofInt 64 f.oy +
      BitVec.ofInt 64 pr.wu * BitVec.ofInt 64 f.uy +
      BitVec.ofInt 64 pr.wv * BitVec.ofInt 64 f.vy = BitVec.ofInt 64 (ffpPipeRingPt f pr).wy ∧
    BitVec.ofInt 64 f.s * BitVec.ofInt 64 pr.w * BitVec.ofInt 64 f.oz +
      BitVec.ofInt 64 pr.wu * BitVec.ofInt 64 f.uz +
      BitVec.ofInt 64 pr.wv * BitVec.ofInt 64 f.vz = BitVec.ofInt 64 (ffpPipeRingPt f pr).wz := by
  dsimp only [ffpPipeRingPt]
  refine ⟨ffp_bv64_ofInt_mul _ _, ?_, ?_, ?_⟩ <;>
    simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]

public theorem brep_ffp_write_pipe_col_wp (Γ : Env) :
    ∀ xs m Q X, brepFfpWritePipeColSpec xs m Q X →
      Func.wp Γ brep_ffp_write_pipe_col.body xs m Q X := by
  dsimp only [brep_ffp_write_pipe_col]
  rintro ⟨pPtr, colU, inpPtr, kBv, ptIdxBv, ⟨⟩⟩ m Q X
    ⟨frPtr, prPtr, frames, profile, du, curvDen, mode, pad, ctrl0, R,
     hcolLe, hm2, hmMax, hn3, hnMax, hModeLe, hkLt, hpiLt, hFrOk, hPrVal, hCtrlLen,
     hm, hRoR, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hInRo := ffp_pipeInRoAt_frame hm (fun mR h => (hRoR mR h).1)
  have hFrRo := ffp_frameRoArrayAt_frame hm (fun mR h => (hRoR mR h).2.1)
  have hPrRo := ffp_ratPt2RoArrayAt_frame hm (fun mR h => (hRoR mR h).2.2)
  have hMem : FfpHoldQ ((FfpRatPt3ArrayAt (pPtr + 256#64) ctrl0 ⋆ R) m) := ⟨hm⟩; clear hm
  rcases hInRo with ⟨hm64, hn64, hdu64, hcd64, hmode64, hpad64, lfrPtr, lm, lprPtr, _, _, _, lmode,
    _⟩
  let k := kBv.toNat; let pi := ptIdxBv.toNat
  have hkLt0 : k < frames.length := by omega
  let f0 := frames[k]'hkLt0; let f1 := frames[k + 1]'hkLt
  let pr := profile[pi]'hpiLt
  have hf0Ok : FfpFrameOk f0 := hFrOk f0 (List.getElem_mem hkLt0)
  have hf1Ok : FfpFrameOk f1 := hFrOk f1 (List.getElem_mem hkLt)
  have hprV : FfpPipeProfPtValid pr := hPrVal pr (List.getElem_mem hpiLt)
  let q0 := ffpPipeRingPt f0 pr; let q1 := ffpPipeRingPt f1 pr
  have hq0D : (ffpPipeStations frames profile).getD (k * profile.length + pi) default = q0 :=
    ffp_pipeStations_getElem frames profile hkLt0 hpiLt
  have hq1D : (ffpPipeStations frames profile).getD ((k + 1) * profile.length + pi) default = q1 :=
    ffp_pipeStations_getElem frames profile hkLt hpiLt
  rcases hPrRo.2 pi hpiLt with ⟨_, lpu, lpv, lpw, _⟩
  rcases hFrRo.2 k hkLt0 with ⟨_, l0ox, l0oy, l0oz, l0ux, l0uy, l0uz, l0vx, l0vy, l0vz, _, _, _,
    l0s, _⟩
  rcases hFrRo.2 (k +
    1) hkLt with ⟨_, l1ox, l1oy, l1oz, l1ux, l1uy, l1uz, l1vx, l1vy, l1vz, _, _, _, l1s, _⟩
  have hmB : frames.length < 2 ^ 16 := by unfold ffpMaxStations at hmMax; omega
  have hnB : profile.length < 2 ^ 16 := by unfold ffpMaxLoopPts at hnMax; omega
  have hFrAddr : ∀ a : Nat, a < frames.length →
      frPtr + BitVec.ofNat 64 a * 112 = frPtr + BitVec.ofNat 64 (112 * a) := fun a ha => by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h112 : (112 : BitVec 64).toNat = 112 := rfl
    rw [BitVec.toNat_mul, h112, ffp_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega
  have hPrAddr : prPtr + ptIdxBv * 32 = prPtr + BitVec.ofNat 64 (32 * pi) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h32 : (32 : BitVec 64).toNat = 32 := rfl
    have hpiEq : ptIdxBv.toNat = pi := rfl
    rw [BitVec.toNat_mul, h32, hpiEq, Nat.mod_eq_of_lt (by omega),
      ffp_bv64_ofNat_toNat (by omega)]; omega
  have hF0Addr : frPtr + kBv * 112 = frPtr + BitVec.ofNat 64 (112 * k) := by
    have := hFrAddr k hkLt0; rwa [BitVec.ofNat_toNat] at this
  have hF1Addr : frPtr + (kBv + 1) * 112 = frPtr + BitVec.ofNat 64 (112 * (k + 1)) := by
    have hk1 : kBv + 1 = BitVec.ofNat 64 (k + 1) :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          ffp_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)])
    rw [hk1]; exact hFrAddr (k + 1) hkLt
  have hBaseBv : ∀ j : Nat, j < 4 →
      pPtr + 256 + (colU * 4 + BitVec.ofNat 64 j) * 32 =
      pPtr + 256#64 + BitVec.ofNat 64 (32 * (colU.toNat * 4 + j)) := fun j hj => by
    have h256 : (256 : BitVec 64) = 256#64 := rfl
    rw [h256]; congr 1; apply BitVec.eq_of_toNat_eq
    have h4 : (4 : BitVec 64).toNat = 4 := rfl
    have h32 : (32 : BitVec 64).toNat = 32 := rfl
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, h4, h32,
      ffp_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega
  have hBase0 : pPtr + 256 + colU * 4 * 32 =
      pPtr + 256#64 + BitVec.ofNat 64 (32 * (colU.toNat * 4)) := by
    have := hBaseBv 0 (by decide); simpa using this
  have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c := fun _ _ _ h => congrArg (· + _) h
  rcases ffp_pipe_ring_bv f0 pr with ⟨hq0wBv, hq0xBv, hq0yBv, hq0zBv⟩
  rcases ffp_pipe_ring_bv f1 pr with ⟨hq1wBv, hq1xBv, hq1yBv, hq1zBv⟩
  apply ffp_wp_load64 lfrPtr
  apply ffp_wp_add_vi; apply ffp_wp_load64 lprPtr
  apply ffp_wp_add_vi; apply ffp_wp_load64 lm
  apply ffp_wp_add_vi; apply ffp_wp_load64 lmode
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hPrAddr lpu
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 8#64 hPrAddr) lpv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 16#64 hPrAddr) lpw
  -- Frame k & Frame k + 1
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 96#64 hF0Addr) l0s; apply ffp_wp_mul_vv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hF0Addr l0ox; apply ffp_wp_mul_vv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 24#64 hF0Addr) l0ux; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 48#64 hF0Addr) l0vx; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 8#64 hF0Addr) l0oy; apply ffp_wp_mul_vv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 32#64 hF0Addr) l0uy; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 56#64 hF0Addr) l0vy; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 16#64 hF0Addr) l0oz; apply ffp_wp_mul_vv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 40#64 hF0Addr) l0uz; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 64#64 hF0Addr) l0vz; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 96#64 hF1Addr) l1s; apply ffp_wp_mul_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv
  apply ffp_wp_load64_at hF1Addr l1ox; apply ffp_wp_mul_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 24#64 hF1Addr) l1ux; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 48#64 hF1Addr) l1vx; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 8#64 hF1Addr) l1oy; apply ffp_wp_mul_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 32#64 hF1Addr) l1uy; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 56#64 hF1Addr) l1vy; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 16#64 hF1Addr) l1oz; apply ffp_wp_mul_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 40#64 hF1Addr) l1uz; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 64#64 hF1Addr) l1vz; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
  apply ffp_wp_mul_vi
  -- Collapse q0/q1 expressions BEFORE branching!
  rw [hq0xBv, hq0yBv, hq0zBv, hq0wBv, hq1xBv, hq1yBv, hq1zBv, hq1wBv]
  apply ffp_wp_jnz_eq
  · intro hc
    dsimp only [Arg.val] at hc
    have hMode0 : mode = ffpModeRuled := by
      have := congrArg BitVec.toNat hc; rw [ffp_bv64_ofNat_toNat hmode64] at this; exact this
    have hC0Lt : colU.toNat * 4 < ctrl0.length := by omega
    have hC1Lt : colU.toNat * 4 + 1 < (ctrl0.set (colU.toNat * 4) q0).length := by simp; omega
    have hEqL : (ctrl0.set (colU.toNat * 4) q0).set (colU.toNat * 4 + 1) q1 =
        (List.range 16).map fun c =>
          if c / 4 = colU.toNat ∧ c % 4 ≤ (if mode = ffpModeCubic then 3 else 1) then
            ffpLoftColEntry (ffpPipeStations frames profile) frames.length profile.length mode k pi
              (c % 4)
          else ctrl0.getD c default := by
      rw [hMode0]; simp only [ffpModeRuled, ffpModeCubic, Nat.reduceEqDiff, ↓reduceIte]
      exact ffp_set2_eq_col_map hCtrlLen hcolLe q0 q1
        (ffpLoftColEntry (ffpPipeStations frames profile) frames.length profile.length 0 k pi)
        (by unfold ffpLoftColEntry ffpModeRuled; dsimp only; simp only [↓reduceIte]; exact hq0D)
        (by unfold ffpLoftColEntry ffpModeRuled; dsimp only; simp only [Nat.reduceEqDiff,
          ↓reduceIte]; exact hq1D)
    have hB1 := hBaseBv 1 (by decide)
    apply ffp_ratPt3ArrayAt_store_cont hC0Lt q0 (ffp_pipeRingPt_inI64 hf0Ok hprV) hMem.val
    intro b0 hb0 ok0 ok1 ok2 ok3 m1 hm1Eq hm1
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hBase0.trans hb0.symm) ok0
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 8#64 (hBase0.trans hb0.symm)) ok1
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 16#64 (hBase0.trans hb0.symm)) ok2
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 24#64 (hBase0.trans hb0.symm)) ok3
    rw [← hm1Eq]
    apply ffp_ratPt3ArrayAt_store_cont hC1Lt q1 (ffp_pipeRingPt_inI64 hf1Ok hprV) hm1
    intro b1 hb1 ok4 ok5 ok6 ok7 m2 hm2Eq hm2'
    rw [hEqL] at hm2'
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hB1.trans hb1.symm) ok4
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 8#64 (hB1.trans hb1.symm)) ok5
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 16#64 (hB1.trans hb1.symm)) ok6
    repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
    apply ffp_wp_store64_at rfl (hOff _ _ 24#64 (hB1.trans hb1.symm)) ok7
    rw [← hm2Eq]
    exact hQ.val 1#64 m2 (Or.inl rfl) ⟨fun _ => Or.inl hMode0, fun _ => rfl⟩
      (fun _ => hm2') (fun h => absurd rfl h)
  intro hcNe
  dsimp only [Arg.val] at hcNe
  have hMode1 : mode = ffpModeCubic := by
    have hne : mode ≠ 0 := by intro h0; apply hcNe; rw [h0]; rfl
    unfold ffpModeCubic at *; omega
  let km := if 0 < k then k - 1 else 0
  let kp2 := if k + 2 < frames.length then k + 2 else frames.length - 1
  have hkmLt : km < frames.length := by dsimp only [km]; split <;> omega
  have hkp2Lt : kp2 < frames.length := by dsimp only [kp2]; split <;> omega
  let fm := frames[km]'hkmLt; let f2 := frames[kp2]'hkp2Lt
  have hfmOk : FfpFrameOk fm := hFrOk fm (List.getElem_mem hkmLt)
  have hf2Ok : FfpFrameOk f2 := hFrOk f2 (List.getElem_mem hkp2Lt)
  let qm := ffpPipeRingPt fm pr; let q2 := ffpPipeRingPt f2 pr
  have hqmD : (ffpPipeStations frames profile).getD (km * profile.length + pi) default = qm :=
    ffp_pipeStations_getElem frames profile hkmLt hpiLt
  have hq2D : (ffpPipeStations frames profile).getD (kp2 * profile.length + pi) default = q2 :=
    ffp_pipeStations_getElem frames profile hkp2Lt hpiLt
  rcases hFrRo.2 km hkmLt with ⟨_, lmox, lmoy, lmoz, lmux, lmuy, lmuz, lmvx, lmvy, lmvz, _, _, _,
    lms, _⟩
  rcases hFrRo.2 kp2 hkp2Lt with ⟨_, l2ox, l2oy, l2oz, l2ux, l2uy, l2uz, l2vx, l2vy, l2vz, _, _, _,
    l2s, _⟩
  rcases ffp_pipe_ring_bv fm pr with ⟨hqmwBv, hqmxBv, hqmyBv, hqmzBv⟩
  rcases ffp_pipe_ring_bv f2 pr with ⟨hq2wBv, hq2xBv, hq2yBv, hq2zBv⟩
  apply wp_join_group (ts := [i64]) (P := fun (kmBv, ()) m' => m = m' ∧ kmBv = BitVec.ofNat 64 km)
  · rintro _ ⟨kmBv, ⟨⟩⟩ m' ⟨rfl, rfl⟩
    dsimp only [Blocks.get]
    apply ffp_wp_sub_vi
    apply wp_join_group (ts := [i64])
      (P := fun (kp2Bv, ()) m' => m = m' ∧ kp2Bv = BitVec.ofNat 64 kp2)
    · rintro _ ⟨kp2Bv, ⟨⟩⟩ m' ⟨rfl, rfl⟩
      dsimp only [Blocks.get]
      have hFmAddr := hFrAddr km hkmLt
      have hF2Addr := hFrAddr kp2 hkp2Lt
      -- Load frame km & kp2
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 96#64 hFmAddr) lms; apply ffp_wp_mul_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv
      apply ffp_wp_load64_at hFmAddr lmox; apply ffp_wp_mul_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 24#64 hFmAddr) lmux; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 48#64 hFmAddr) lmvx; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 8#64 hFmAddr) lmoy; apply ffp_wp_mul_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 32#64 hFmAddr) lmuy; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 56#64 hFmAddr) lmvy; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 16#64 hFmAddr) lmoz; apply ffp_wp_mul_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 40#64 hFmAddr) lmuz; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 64#64 hFmAddr) lmvz; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 96#64 hF2Addr) l2s; apply ffp_wp_mul_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv
      apply ffp_wp_load64_at hF2Addr l2ox; apply ffp_wp_mul_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 24#64 hF2Addr) l2ux; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 48#64 hF2Addr) l2vx; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 8#64 hF2Addr) l2oy; apply ffp_wp_mul_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 32#64 hF2Addr) l2uy; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 56#64 hF2Addr) l2vy; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 16#64 hF2Addr) l2oz; apply ffp_wp_mul_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 40#64 hF2Addr) l2uz; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
      apply ffp_wp_load64_at (hOff _ _ 64#64 hF2Addr) l2vz; apply ffp_wp_mul_vv; apply ffp_wp_add_vv
      apply ffp_wp_mul_iv; apply ffp_wp_add_vv; apply ffp_wp_sub_vv
      apply ffp_wp_mul_iv; apply ffp_wp_add_vv; apply ffp_wp_sub_vv
      rw [hqmxBv, hqmyBv, hqmzBv, hqmwBv, hq2xBv, hq2yBv, hq2zBv, hq2wBv]
      have hp0I := ffp_pipeCatmullPt_inI64 hfmOk hf0Ok hf1Ok hf2Ok hprV 0
      have hp1I := ffp_pipeCatmullPt_inI64 hfmOk hf0Ok hf1Ok hf2Ok hprV 1
      have hp2I := ffp_pipeCatmullPt_inI64 hfmOk hf0Ok hf1Ok hf2Ok hprV 2
      have hp3I := ffp_pipeCatmullPt_inI64 hfmOk hf0Ok hf1Ok hf2Ok hprV 3
      let p0 := ffpCatmullPt qm q0 q1 q2 0
      let p1 := ffpCatmullPt qm q0 q1 q2 1
      let p2 := ffpCatmullPt qm q0 q1 q2 2
      let p3 := ffpCatmullPt qm q0 q1 q2 3
      have hc1wI : ffpInI64 (6 * q0.w + q1.w - qm.w) := hp1I.2.2.2
      have hc2wI : ffpInI64 (6 * q1.w + q0.w - q2.w) := hp2I.2.2.2
      have h6I : (6 : BitVec 64) = BitVec.ofInt 64 6 := rfl
      have h1I : (1 : BitVec 64) = BitVec.ofInt 64 1 := rfl
      have hpwPos : 1 ≤ pr.w := hprV.1.1
      have hf0D : frames.getD k default = f0 := ffp_getD_eq _ hkLt0
      have hf1D : frames.getD (k + 1) default = f1 := ffp_getD_eq _ hkLt
      have hfmD : frames.getD km default = fm := ffp_getD_eq _ hkmLt
      have hf2D : frames.getD kp2 default = f2 := ffp_getD_eq _ hkp2Lt
      have hc1Fac : 6 * q0.w + q1.w - qm.w = (6 * f0.s + f1.s - fm.s) * pr.w := by
        dsimp only [q0, q1, qm, ffpPipeRingPt]
        rw [Int.sub_mul, Int.add_mul, Int.mul_assoc]
      have hc2Fac : 6 * q1.w + q0.w - q2.w = (6 * f1.s + f0.s - f2.s) * pr.w := by
        dsimp only [q0, q1, q2, ffpPipeRingPt]
        rw [Int.sub_mul, Int.add_mul, Int.mul_assoc]
      apply ffp_wp_jnz_slt
      · intro hc1Bad
        dsimp only [Arg.val] at hc1Bad
        have hlt : 6 * q0.w + q1.w - qm.w < 1 := by
          rw [h6I, h1I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub] at hc1Bad
          exact (ffp_bv64_ofInt_slt_true_iff hc1wI ⟨by decide, by decide⟩).mp hc1Bad
        have hNot : ¬ (mode = ffpModeRuled ∨
            (1 ≤ 6 * (frames.getD k default).s + (frames.getD (k + 1) default).s -
              (frames.getD km default).s ∧
             1 ≤ 6 * (frames.getD (k + 1) default).s + (frames.getD k default).s -
              (frames.getD kp2 default).s)) := by
          rintro (h0 | ⟨h1, _⟩)
          · unfold ffpModeRuled ffpModeCubic at *; omega
          rw [hf0D, hf1D, hfmD] at h1
          have := (ffp_mul_pos_ge1_iff hpwPos).mpr h1; omega
        exact hQ.val 6#64 m (Or.inr rfl) (ffp_fail6_iff hNot)
          (fun h => absurd h (by decide)) (fun _ => hMem.val)
      intro hc1Ok
      dsimp only [Arg.val] at hc1Ok
      apply ffp_wp_jnz_slt
      · intro hc2Bad
        dsimp only [Arg.val] at hc2Bad
        have hlt : 6 * q1.w + q0.w - q2.w < 1 := by
          rw [h6I, h1I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub] at hc2Bad
          exact (ffp_bv64_ofInt_slt_true_iff hc2wI ⟨by decide, by decide⟩).mp hc2Bad
        have hNot : ¬ (mode = ffpModeRuled ∨
            (1 ≤ 6 * (frames.getD k default).s + (frames.getD (k + 1) default).s -
              (frames.getD km default).s ∧
             1 ≤ 6 * (frames.getD (k + 1) default).s + (frames.getD k default).s -
              (frames.getD kp2 default).s)) := by
          rintro (h0 | ⟨_, h2⟩)
          · unfold ffpModeRuled ffpModeCubic at *; omega
          rw [hf0D, hf1D, hf2D] at h2
          have := (ffp_mul_pos_ge1_iff hpwPos).mpr h2; omega
        exact hQ.val 6#64 m (Or.inr rfl) (ffp_fail6_iff hNot)
          (fun h => absurd h (by decide)) (fun _ => hMem.val)
      intro hc2Ok
      dsimp only [Arg.val] at hc2Ok
      have hw1 : 1 ≤ 6 * f0.s + f1.s - fm.s := by
        rw [h6I, h1I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub] at hc1Ok
        have hq := (ffp_bv64_ofInt_slt_false_iff hc1wI ⟨by decide, by decide⟩).mp hc1Ok
        rw [hc1Fac] at hq; exact (ffp_mul_pos_ge1_iff hpwPos).mp hq
      have hw2 : 1 ≤ 6 * f1.s + f0.s - f2.s := by
        rw [h6I, h1I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub] at hc2Ok
        have hq := (ffp_bv64_ofInt_slt_false_iff hc2wI ⟨by decide, by decide⟩).mp hc2Ok
        rw [hc2Fac] at hq; exact (ffp_mul_pos_ge1_iff hpwPos).mp hq
      have hC0Lt : colU.toNat * 4 < ctrl0.length := by omega
      have hC1Lt : colU.toNat * 4 + 1 < (ctrl0.set (colU.toNat * 4) p0).length := by simp; omega
      have hC2Lt : colU.toNat * 4 + 2 < ((ctrl0.set (colU.toNat * 4) p0).set (colU.toNat * 4 +
        1) p1).length := by simp; omega
      have hC3Lt : colU.toNat * 4 + 3 < (((ctrl0.set (colU.toNat * 4) p0).set (colU.toNat * 4 +
        1) p1).set (colU.toNat * 4 + 2) p2).length := by simp; omega
      have hEqL : (((ctrl0.set (colU.toNat * 4) p0).set (colU.toNat * 4 + 1) p1).set
          (colU.toNat * 4 + 2) p2).set (colU.toNat * 4 + 3) p3 =
          (List.range 16).map fun c =>
            if c / 4 = colU.toNat ∧ c % 4 ≤ (if mode = ffpModeCubic then 3 else 1) then
              ffpLoftColEntry (ffpPipeStations frames profile) frames.length profile.length mode k
                pi (c % 4)
            else ctrl0.getD c default := by
        rw [hMode1]; simp only [↓reduceIte]
        exact ffp_set4_eq_col_map hCtrlLen hcolLe p0 p1 p2 p3
          (ffpLoftColEntry (ffpPipeStations frames profile) frames.length profile.length
            ffpModeCubic k pi)
          (by unfold ffpLoftColEntry ffpModeCubic ffpModeRuled; dsimp only; simp only
            [Nat.reduceEqDiff, ↓reduceIte]; rw [hq0D, hq1D, hqmD, hq2D])
          (by unfold ffpLoftColEntry ffpModeCubic ffpModeRuled; dsimp only; simp only
            [Nat.reduceEqDiff, ↓reduceIte]; rw [hq0D, hq1D, hqmD, hq2D])
          (by unfold ffpLoftColEntry ffpModeCubic ffpModeRuled; dsimp only; simp only
            [Nat.reduceEqDiff, ↓reduceIte]; rw [hq0D, hq1D, hqmD, hq2D])
          (by unfold ffpLoftColEntry ffpModeCubic ffpModeRuled; dsimp only; simp only
            [Nat.reduceEqDiff, ↓reduceIte]; rw [hq0D, hq1D, hqmD, hq2D])
      have hEqArith : ∀ (a b c : Int), (6 : BitVec 64) * BitVec.ofInt 64 a +
        BitVec.ofInt 64 b - BitVec.ofInt 64 c =
          BitVec.ofInt 64 (6 * a + b - c) := fun a b c => by
        rw [h6I, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add, ffp_bv64_ofInt_sub]
      have hEq6 : ∀ a : Int, (6 : BitVec 64) * BitVec.ofInt 64 a = BitVec.ofInt 64 (6 * a)
        := fun a => by
        rw [h6I, ffp_bv64_ofInt_mul]
      have hB1 := hBaseBv 1 (by decide)
      have hB2 := hBaseBv 2 (by decide)
      have hB3 := hBaseBv 3 (by decide)
      apply ffp_ratPt3ArrayAt_store_cont hC0Lt p0 hp0I hMem.val
      intro b0 hb0 ok0 ok1 ok2 ok3 m1 hm1Eq hm1
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q0.wx) (hBase0.trans hb0.symm) ok0
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q0.wy) (hOff _ _ 8#64 (hBase0.trans hb0.symm)) ok1
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q0.wz) (hOff _ _ 16#64 (hBase0.trans hb0.symm)) ok2
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (show _ = BitVec.ofInt 64 p0.w from hEq6 q0.w)
        (hOff _ _ 24#64 (hBase0.trans hb0.symm)) ok3
      rw [← hm1Eq]
      apply ffp_ratPt3ArrayAt_store_cont hC1Lt p1 hp1I hm1
      intro b1 hb1 ok4 ok5 ok6 ok7 m2 hm2Eq hm2'
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q0.wx q1.wx qm.wx) (hB1.trans hb1.symm) ok4
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q0.wy q1.wy qm.wy) (hOff _ _ 8#64 (hB1.trans hb1.symm)) ok5
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q0.wz q1.wz qm.wz) (hOff _ _ 16#64 (hB1.trans hb1.symm)) ok6
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (show _ = BitVec.ofInt 64 p1.w from hEqArith q0.w q1.w qm.w)
        (hOff _ _ 24#64 (hB1.trans hb1.symm)) ok7
      rw [← hm2Eq]
      apply ffp_ratPt3ArrayAt_store_cont hC2Lt p2 hp2I hm2'
      intro b2 hb2 ok8 ok9 ok10 ok11 m3 hm3Eq hm3'
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q1.wx q0.wx q2.wx) (hB2.trans hb2.symm) ok8
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q1.wy q0.wy q2.wy) (hOff _ _ 8#64 (hB2.trans hb2.symm)) ok9
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEqArith q1.wz q0.wz q2.wz) (hOff _ _ 16#64 (hB2.trans hb2.symm))
        ok10
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (show _ = BitVec.ofInt 64 p2.w from hEqArith q1.w q0.w q2.w)
        (hOff _ _ 24#64 (hB2.trans hb2.symm)) ok11
      rw [← hm3Eq]
      apply ffp_ratPt3ArrayAt_store_cont hC3Lt p3 hp3I hm3'
      intro b3 hb3 ok12 ok13 ok14 ok15 m4 hm4Eq hm4'
      rw [hEqL] at hm4'
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q1.wx) (hB3.trans hb3.symm) ok12
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q1.wy) (hOff _ _ 8#64 (hB3.trans hb3.symm)) ok13
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (hEq6 q1.wz) (hOff _ _ 16#64 (hB3.trans hb3.symm)) ok14
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_store64_at (show _ = BitVec.ofInt 64 p3.w from hEq6 q1.w)
        (hOff _ _ 24#64 (hB3.trans hb3.symm)) ok15
      rw [← hm4Eq]
      exact hQ.val 1#64 m4 (Or.inl rfl)
        ⟨fun _ => Or.inr (by rw [hf0D, hf1D, hfmD, hf2D]; exact ⟨hw1, hw2⟩), fun _ => rfl⟩
        (fun _ => hm4') (fun h => absurd rfl h)
    intro Jkp2 hJkp2; apply ffp_wp_add; apply ffp_wp_jnz_ult
    · intro hlt'; dsimp only [Arg.val] at hlt'; apply ffp_wp_add
      have hlt : k + 2 < frames.length := by
        have h2 : (2 : BitVec 64).toNat = 2 := rfl
        rw [ffp_bv64_ofNat_toNat hm64, BitVec.toNat_add, h2,
          Nat.mod_eq_of_lt (by omega)] at hlt'; exact hlt'
      apply hJkp2 _ m; refine ⟨rfl, ?_⟩
      dsimp only [kp2]; rw [ite_eq_left hlt]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, k]
    intro hnl'
    dsimp only [Arg.val] at hnl'
    have hnl : ¬ k + 2 < frames.length := by
      have h2 : (2 : BitVec 64).toNat = 2 := rfl
      rw [ffp_bv64_ofNat_toNat hm64, BitVec.toNat_add, h2,
        Nat.mod_eq_of_lt (by omega)] at hnl'; exact hnl'
    apply hJkp2 _ m
    refine ⟨rfl, ?_⟩
    dsimp only [kp2]; rw [ite_eq_right hnl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  intro Jkm hJkm
  apply ffp_wp_jnz_ugt
  · intro hgt'
    dsimp only [Arg.val] at hgt'
    apply ffp_wp_sub
    have hgt : 0 < k := by
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0] at hgt'; exact hgt'
    apply hJkm _ m
    refine ⟨rfl, ?_⟩
    dsimp only [km]; rw [ite_eq_left hgt]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, k]; omega
  intro hng'
  dsimp only [Arg.val] at hng'
  have hng : ¬ 0 < k := by
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [h0] at hng'; exact hng'
  apply hJkm _ m
  refine ⟨rfl, ?_⟩
  dsimp only [km]; rw [ite_eq_right hng]; rfl

#assert_std3 brep_ffp_write_pipe_col_wp

/-! ## 4. Patch AABB Certifier WP Proof (`8`) & Shared Min/Max/Prefix Helpers -/

public theorem ffp_wp_min_join {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Int} (ha : ffpInI64 a) (hb : ffpInI64 b)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (body (BitVec.ofInt 64 (min b a), ())) m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons body Blocks.nil) fun Js =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b), ()) }
          fun p => Expr.jnz (Arg.var p.1)
            (Expr.jump Js.1 (Arg.var (BitVec.ofInt 64 a), ()))
            (Expr.jump Js.1 (Arg.var (BitVec.ofInt 64 b), ()))) m := by
  apply wp_join_group (ts := [i64]) (P := fun (v, ()) m' => m' = m ∧ v = BitVec.ofInt 64 (min b a))
  · rintro _ ⟨v, ⟨⟩⟩ m' ⟨rfl, rfl⟩; exact hk
  intro J hJ
  apply ffp_wp_jnz_slt
  · intro hlt
    dsimp only [Arg.val] at hlt
    have hab : a < b := (ffp_bv64_ofInt_slt_true_iff ha hb).mp hlt
    apply hJ _ m; refine ⟨rfl, ?_⟩; dsimp only [Arg.val]; congr 1
    exact (Int.min_eq_right (by omega)).symm
  intro hge
  dsimp only [Arg.val] at hge
  have hba : b ≤ a := (ffp_bv64_ofInt_slt_false_iff ha hb).mp hge
  apply hJ _ m; refine ⟨rfl, ?_⟩; dsimp only [Arg.val]; congr 1
  exact (Int.min_eq_left hba).symm

public theorem ffp_wp_max_join {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a b : Int} (ha : ffpInI64 a) (hb : ffpInI64 b)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (body (BitVec.ofInt 64 (max b a), ())) m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons body Blocks.nil) fun Js =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b), ()) }
          fun p => Expr.jnz (Arg.var p.1)
            (Expr.jump Js.1 (Arg.var (BitVec.ofInt 64 a), ()))
            (Expr.jump Js.1 (Arg.var (BitVec.ofInt 64 b), ()))) m := by
  apply wp_join_group (ts := [i64]) (P := fun (v, ()) m' => m' = m ∧ v = BitVec.ofInt 64 (max b a))
  · rintro _ ⟨v, ⟨⟩⟩ m' ⟨rfl, rfl⟩; exact hk
  intro J hJ
  apply ffp_wp_jnz_sgt
  · intro hgt
    dsimp only [Arg.val] at hgt
    have hba : b < a := (ffp_bv64_ofInt_slt_true_iff hb ha).mp hgt
    apply hJ _ m; refine ⟨rfl, ?_⟩; dsimp only [Arg.val]; congr 1
    exact (Int.max_eq_right (by omega)).symm
  intro hle
  dsimp only [Arg.val] at hle
  have hab : a ≤ b := (ffp_bv64_ofInt_slt_false_iff hb ha).mp hle
  apply hJ _ m; refine ⟨rfl, ?_⟩; dsimp only [Arg.val]; congr 1
  exact (Int.max_eq_left hab).symm

@[expose] public def ffpActivePairsUpTo (dv i j : Nat) : List (Nat × Nat) :=
  ((List.range i).flatMap fun i' => (List.range (dv + 1)).map fun j' => (i', j')) ++
  ((List.range j).map fun j' => (i, j'))

public theorem ffpActivePairsUpTo_zero (dv : Nat) : ffpActivePairsUpTo dv 0 0 = [] := rfl

public theorem ffpActivePairsUpTo_succ_j (dv i j : Nat) :
    ffpActivePairsUpTo dv i (j + 1) = ffpActivePairsUpTo dv i j ++ [(i, j)] := by
  unfold ffpActivePairsUpTo
  rw [List.range_succ (n := j), List.map_append, List.map_singleton, List.append_assoc]

public theorem ffpActivePairsUpTo_succ_i (dv i : Nat) :
    ffpActivePairsUpTo dv (i + 1) 0 = ffpActivePairsUpTo dv i (dv + 1) := by
  unfold ffpActivePairsUpTo
  rw [List.range_succ (n := i), List.flatMap_append, List.flatMap_singleton, List.range_zero,
    List.map_nil, List.append_nil]

public theorem ffpActivePairsUpTo_full (du dv : Nat) :
    ffpActivePairsUpTo dv (du + 1) 0 = ffpActivePairs du dv := by
  unfold ffpActivePairsUpTo ffpActivePairs
  simp only [List.range_zero, List.map_nil, List.append_nil]

@[expose] public def ffpSingleBox (q : FfpRatPt3) : FfpBox3 :=
  let d := q.w.toNat
  { xmin := ffpFloorDiv q.wx d, xmax := ffpCeilDiv q.wx d
    ymin := ffpFloorDiv q.wy d, ymax := ffpCeilDiv q.wy d
    zmin := ffpFloorDiv q.wz d, zmax := ffpCeilDiv q.wz d
    scaleDen := 1, pad := 0 }

@[expose] public def ffpMergeBox (b : FfpBox3) (q : FfpRatPt3) : FfpBox3 :=
  let d := q.w.toNat
  { xmin := min b.xmin (ffpFloorDiv q.wx d), xmax := max b.xmax (ffpCeilDiv q.wx d)
    ymin := min b.ymin (ffpFloorDiv q.wy d), ymax := max b.ymax (ffpCeilDiv q.wy d)
    zmin := min b.zmin (ffpFloorDiv q.wz d), zmax := max b.zmax (ffpCeilDiv q.wz d)
    scaleDen := 1, pad := 0 }

@[expose] public def ffpBoxAcc : List FfpRatPt3 → Option FfpBox3
  | [] => none
  | q0 :: rest => some (ffpBoxOfCtrlsAux rest (ffpSingleBox q0))

private theorem ffpBoxOfCtrlsAux_append (pts : List FfpRatPt3) (q : FfpRatPt3) (acc : FfpBox3) :
    ffpBoxOfCtrlsAux (pts ++ [q]) acc = ffpMergeBox (ffpBoxOfCtrlsAux pts acc) q := by
  induction pts generalizing acc with
  | nil => rfl
  | cons p rest ih => exact ih _

public theorem ffpBoxAcc_snoc (pts : List FfpRatPt3) (q : FfpRatPt3) :
    ffpBoxAcc (pts ++ [q]) =
      some (match ffpBoxAcc pts with | none => ffpSingleBox q | some b => ffpMergeBox b q) := by
  cases pts with
  | nil => rfl
  | cons q0 rest =>
    simp only [List.cons_append, ffpBoxAcc]
    rw [ffpBoxOfCtrlsAux_append]

public theorem ffpBoxAcc_activeCtrls (pt : FfpPatch) :
    ffpBoxAcc (ffpActiveCtrls pt) = some (ffpComputePatchAabb pt) := by
  unfold ffpComputePatchAabb ffpActiveCtrls ffpActivePairs
  have hne : (List.range (pt.degU + 1)).flatMap (fun i =>
      (List.range (pt.degV + 1)).map fun j => (i, j)) ≠ [] := by
    rw [List.range_succ_eq_map (n := pt.degU), List.flatMap_cons,
      List.range_succ_eq_map (n := pt.degV), List.map_cons]; simp
  cases h : ((List.range (pt.degU + 1)).flatMap fun i =>
      (List.range (pt.degV +
        1)).map fun j => (i, j)).map (fun ij => ffpCtrlAt pt.ctrl ij.1 ij.2) with
  | nil =>
    have := List.map_eq_nil_iff.mp h
    exact absurd this hne
  | cons q0 rest => rfl

public theorem ffp_floorDiv_bnd {v : Int} {d : Nat} (hv : ffpInBound v ffpPatchCoordBound)
    (hd : 1 ≤ d) : -(2 ^ 31 : Int) ≤ ffpFloorDiv v d ∧ ffpFloorDiv v d ≤ (2 ^ 31 : Int) := by
  unfold ffpInBound ffpPatchCoordBound at hv
  unfold ffpFloorDiv
  split
  · have hn : v.toNat / d ≤ 2 ^ 30 := Nat.le_trans (Nat.div_le_self _ _) (by omega)
    have h0 : (0 : Int) ≤ ((v.toNat / d : Nat) : Int) := Int.natCast_nonneg _
    have h1 : ((v.toNat / d : Nat) : Int) ≤ ((2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr hn
    exact ⟨by omega, by omega⟩
  have h1 : ((-v).toNat + d - 1) / d ≤ ((-v).toNat + d) / d := Nat.div_le_div_right (by omega)
  have h2 : ((-v).toNat + d) / d = (-v).toNat / d + 1 := Nat.add_div_right _ (by omega)
  have h3 : (-v).toNat / d ≤ (-v).toNat := Nat.div_le_self _ _
  have hn : ((-v).toNat + d - 1) / d ≤ 2 ^ 30 + 1 := by omega
  have h0 : (0 : Int) ≤ ((((-v).toNat + d - 1) / d : Nat) : Int) := Int.natCast_nonneg _
  have h4 : ((((-v).toNat + d - 1) / d : Nat) : Int) ≤ ((2 ^ 30 +
    1 : Nat) : Int) := Int.ofNat_le.mpr hn
  exact ⟨by omega, by omega⟩

public theorem ffp_ceilDiv_bnd {v : Int} {d : Nat} (hv : ffpInBound v ffpPatchCoordBound)
    (hd : 1 ≤ d) : -(2 ^ 31 : Int) ≤ ffpCeilDiv v d ∧ ffpCeilDiv v d ≤ (2 ^ 31 : Int) := by
  unfold ffpInBound ffpPatchCoordBound at hv
  unfold ffpCeilDiv
  split
  · have h1 : (v.toNat + d - 1) / d ≤ (v.toNat + d) / d := Nat.div_le_div_right (by omega)
    have h2 : (v.toNat + d) / d = v.toNat / d + 1 := Nat.add_div_right _ (by omega)
    have h3 : v.toNat / d ≤ v.toNat := Nat.div_le_self _ _
    have hn : (v.toNat + d - 1) / d ≤ 2 ^ 30 + 1 := by omega
    have h0 : (0 : Int) ≤ (((v.toNat + d - 1) / d : Nat) : Int) := Int.natCast_nonneg _
    have h4 : (((v.toNat + d - 1) / d : Nat) : Int) ≤ ((2 ^ 30 +
      1 : Nat) : Int) := Int.ofNat_le.mpr hn
    exact ⟨by omega, by omega⟩
  have hn : (-v).toNat / d ≤ 2 ^ 30 := Nat.le_trans (Nat.div_le_self _ _) (by omega)
  have h0 : (0 : Int) ≤ (((-v).toNat / d : Nat) : Int) := Int.natCast_nonneg _
  have h1 : (((-v).toNat / d : Nat) : Int) ≤ ((2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr hn
  exact ⟨by omega, by omega⟩

public theorem ffp_boxAcc_inI64 {pts : List FfpRatPt3} (hpts : ∀ q ∈ pts, FfpPatchPtValid q)
    {b : FfpBox3} (hb : ffpBoxAcc pts = some b) : FfpBox3InI64 b := by
  have hBnd : ∀ (acc : FfpBox3) (rest : List FfpRatPt3),
      (-(2 ^ 31 : Int) ≤ acc.xmin ∧ acc.xmin ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ acc.xmax ∧ acc.xmax ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ acc.ymin ∧ acc.ymin ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ acc.ymax ∧ acc.ymax ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ acc.zmin ∧ acc.zmin ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ acc.zmax ∧ acc.zmax ≤ 2 ^ 31 ∧
       acc.scaleDen = 1 ∧ acc.pad = 0) →
      (∀ q ∈ rest, FfpPatchPtValid q) →
      (-(2 ^ 31 : Int) ≤ (ffpBoxOfCtrlsAux rest acc).xmin ∧
        (ffpBoxOfCtrlsAux rest acc).xmin ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ (ffpBoxOfCtrlsAux rest acc).xmax ∧
         (ffpBoxOfCtrlsAux rest acc).xmax ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ (ffpBoxOfCtrlsAux rest acc).ymin ∧
         (ffpBoxOfCtrlsAux rest acc).ymin ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ (ffpBoxOfCtrlsAux rest acc).ymax ∧
         (ffpBoxOfCtrlsAux rest acc).ymax ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ (ffpBoxOfCtrlsAux rest acc).zmin ∧
         (ffpBoxOfCtrlsAux rest acc).zmin ≤ 2 ^ 31 ∧
       -(2 ^ 31 : Int) ≤ (ffpBoxOfCtrlsAux rest acc).zmax ∧
         (ffpBoxOfCtrlsAux rest acc).zmax ≤ 2 ^ 31 ∧
       (ffpBoxOfCtrlsAux rest acc).scaleDen = 1 ∧ (ffpBoxOfCtrlsAux rest acc).pad = 0) := by
    intro acc rest hA hR
    induction rest generalizing acc with
    | nil => exact hA
    | cons q rs ih =>
      have hq := hR q (by simp)
      have hd1 : 1 ≤ q.w.toNat := by have := hq.1.1; omega
      have hxlo := ffp_floorDiv_bnd hq.2.1 hd1; have hxhi := ffp_ceilDiv_bnd hq.2.1 hd1
      have hylo := ffp_floorDiv_bnd hq.2.2.1 hd1; have hyhi := ffp_ceilDiv_bnd hq.2.2.1 hd1
      have hzlo := ffp_floorDiv_bnd hq.2.2.2 hd1; have hzhi := ffp_ceilDiv_bnd hq.2.2.2 hd1
      rcases hA with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _, _⟩
      exact ih _ ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl, rfl⟩
        (fun x hx => hR x (by simp [hx]))
  cases pts with
  | nil => simp [ffpBoxAcc] at hb
  | cons q0 rest =>
    simp only [ffpBoxAcc, Option.some.injEq] at hb; subst hb
    have hq0 := hpts q0 (by simp)
    have hd1 : 1 ≤ q0.w.toNat := by have := hq0.1.1; omega
    have hxlo := ffp_floorDiv_bnd hq0.2.1 hd1; have hxhi := ffp_ceilDiv_bnd hq0.2.1 hd1
    have hylo := ffp_floorDiv_bnd hq0.2.2.1 hd1; have hyhi := ffp_ceilDiv_bnd hq0.2.2.1 hd1
    have hzlo := ffp_floorDiv_bnd hq0.2.2.2 hd1; have hzhi := ffp_ceilDiv_bnd hq0.2.2.2 hd1
    have hr := hBnd (ffpSingleBox q0) rest
      ⟨hxlo.1, hxlo.2, hxhi.1, hxhi.2, hylo.1, hylo.2, hyhi.1, hyhi.2,
       hzlo.1, hzlo.2, hzhi.1, hzhi.2, rfl, rfl⟩
      (fun x hx => hpts x (by simp [hx]))
    rcases hr with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩
    unfold FfpBox3InI64 ffpInI64
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

public theorem ffp_patchAt_unpack {p : BitVec 64} {pt : FfpPatch} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FfpPatchAt p pt ⋆ R) m) :
    pt.degU < 2 ^ 64 ∧ pt.degV < 2 ^ 64 ∧
    pt.knotsU.length = 8 ∧ pt.knotsV.length = 8 ∧ pt.ctrl.length = 16 ∧
    loadVal m i64 p = some (BitVec.ofNat 64 pt.degU) ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 pt.degV) ∧
    (∀ (k : Nat) (hk : k < pt.ctrl.length),
      FfpRatPt3RoAt (p + 256#64 + BitVec.ofNat 64 (32 * k)) (pt.ctrl[k]'hk) m) := by
  obtain ⟨mP, mR, hu, hdj, ⟨hCtrlLen, hSub⟩, hR⟩ := sep_iff.mp hm
  have hFull : (FfpPatchHdrAt p pt.degU pt.degV pt.patchId pt.nKnotsU pt.nKnotsV
      pt.seamFlags pt.pad0 pt.pad1 ⋆
    FfpBox3At (p + 64#64) pt.aabb ⋆
    FfpKnotsAt (p + 128#64) pt.knotsU ⋆
    FfpKnotsAt (p + 192#64) pt.knotsV ⋆
    FfpRatPt3ArrayAt (p + 256#64) pt.ctrl ⋆ R) m := by
    have h1 := sep_iff.mpr ⟨mP, mR, hu, hdj, hSub, hR⟩; fperm h1
  obtain ⟨mH, mRest1, hu1, hdj1, ⟨hdu, hdv, _, _, _, _, _, _, hArrH⟩, hRest1⟩ :=
    sep_iff.mp (by fperm hFull : (FfpPatchHdrAt p pt.degU pt.degV pt.patchId pt.nKnotsU pt.nKnotsV
      pt.seamFlags pt.pad0 pt.pad1 ⋆ _) m)
  rw [ffp_array64_eight_eq] at hArrH
  have hmH : ((cell64 p (BitVec.ofNat 64 pt.degU) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 pt.degV) ⋆
      cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) _ ⋆ cell64 (p + 32#64) _ ⋆
      cell64 (p + 40#64) _ ⋆ cell64 (p + 48#64) _ ⋆ cell64 (p + 56#64) _) ⋆ Eq mRest1) m :=
    sep_iff.mpr ⟨mH, mRest1, hu1, hdj1, hArrH, rfl⟩
  obtain ⟨_, _, _, _, ⟨hKu, _⟩, _⟩ := sep_iff.mp
    (by fperm hFull : (FfpKnotsAt (p + 128#64) pt.knotsU ⋆ _) m)
  obtain ⟨_, _, _, _, ⟨hKv, _⟩, _⟩ := sep_iff.mp
    (by fperm hFull : (FfpKnotsAt (p + 192#64) pt.knotsV ⋆ _) m)
  refine ⟨hdu, hdv, hKu, hKv, hCtrlLen, loadVal_cell64 (fperm% hmH), loadVal_cell64 (fperm% hmH),
    fun k hk => ?_⟩
  exact ffp_ratPt3ArrayAt_load (p := p + 256#64) (qs := pt.ctrl)
    (by fperm hFull : (FfpRatPt3ArrayAt (p + 256#64) pt.ctrl ⋆ _) m) hk

public theorem ffp_patchAt_store_aabb_cont {p : BitVec 64} {pt : FfpPatch}
    (bNew : FfpBox3) (hI : FfpBox3InI64 bNew) {R : Mem 64 → Prop} {m : Mem 64} {P : Mem 64 → Prop}
    (hm : (FfpPatchAt p pt ⋆ R) m)
    (hCont : ∀ (base : BitVec 64), base = p + 64#64 →
      storeOk m i64 base →
      storeOk (storeMem m i64 base (BitVec.ofInt 64 bNew.xmin)) i64 (base + 8#64) →
      storeOk (storeMem (storeMem m i64 base (BitVec.ofInt 64 bNew.xmin)) i64 (base + 8#64)
        (BitVec.ofInt 64 bNew.xmax)) i64 (base + 16#64) →
      storeOk (storeMem (storeMem (storeMem m i64 base (BitVec.ofInt 64 bNew.xmin)) i64 (base +
        8#64)
        (BitVec.ofInt 64 bNew.xmax)) i64 (base + 16#64) (BitVec.ofInt 64 bNew.ymin)) i64 (base +
          24#64) →
      storeOk (storeMem (storeMem (storeMem (storeMem m i64 base (BitVec.ofInt 64 bNew.xmin)) i64
        (base + 8#64)
        (BitVec.ofInt 64 bNew.xmax)) i64 (base + 16#64) (BitVec.ofInt 64 bNew.ymin)) i64 (base +
          24#64)
        (BitVec.ofInt 64 bNew.ymax)) i64 (base + 32#64) →
      storeOk (storeMem (storeMem (storeMem (storeMem (storeMem m i64 base (BitVec.ofInt 64
        bNew.xmin)) i64 (base + 8#64)
        (BitVec.ofInt 64 bNew.xmax)) i64 (base + 16#64) (BitVec.ofInt 64 bNew.ymin)) i64 (base +
          24#64)
        (BitVec.ofInt 64 bNew.ymax)) i64 (base + 32#64) (BitVec.ofInt 64 bNew.zmin)) i64 (base +
          40#64) →
      storeOk (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m i64 base (BitVec.ofInt
        64 bNew.xmin)) i64 (base + 8#64)
        (BitVec.ofInt 64 bNew.xmax)) i64 (base + 16#64) (BitVec.ofInt 64 bNew.ymin)) i64 (base +
          24#64)
        (BitVec.ofInt 64 bNew.ymax)) i64 (base + 32#64) (BitVec.ofInt 64 bNew.zmin)) i64 (base +
          40#64)
        (BitVec.ofInt 64 bNew.zmax)) i64 (base + 48#64) →
      storeOk (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m i64 base
        (BitVec.ofInt 64 bNew.xmin)) i64 (base + 8#64)
        (BitVec.ofInt 64 bNew.xmax)) i64 (base + 16#64) (BitVec.ofInt 64 bNew.ymin)) i64 (base +
          24#64)
        (BitVec.ofInt 64 bNew.ymax)) i64 (base + 32#64) (BitVec.ofInt 64 bNew.zmin)) i64 (base +
          40#64)
        (BitVec.ofInt 64 bNew.zmax)) i64 (base +
          48#64) (BitVec.ofInt 64 bNew.scaleDen)) i64 (base + 56#64) →
      ∀ (m8 : Mem 64), m8 =
        storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m
        i64 base (BitVec.ofInt 64 bNew.xmin)) i64 (base + 8#64) (BitVec.ofInt 64 bNew.xmax))
        i64 (base + 16#64) (BitVec.ofInt 64 bNew.ymin)) i64 (base +
          24#64) (BitVec.ofInt 64 bNew.ymax))
        i64 (base + 32#64) (BitVec.ofInt 64 bNew.zmin)) i64 (base +
          40#64) (BitVec.ofInt 64 bNew.zmax))
        i64 (base + 48#64) (BitVec.ofInt 64 bNew.scaleDen)) i64 (base +
          56#64) (BitVec.ofInt 64 bNew.pad) →
      (FfpPatchAt p { pt with aabb := bNew } ⋆ R) m8 → P m) : P m := by
  obtain ⟨mP, mR, hu, hdj, ⟨hCtrlLen, hSub⟩, hR⟩ := sep_iff.mp hm
  have hBox : (FfpBox3At (p + 64#64) pt.aabb ⋆
      (FfpPatchHdrAt p pt.degU pt.degV pt.patchId pt.nKnotsU pt.nKnotsV
        pt.seamFlags pt.pad0 pt.pad1 ⋆
       FfpKnotsAt (p + 128#64) pt.knotsU ⋆
       FfpKnotsAt (p + 192#64) pt.knotsV ⋆
       FfpRatPt3ArrayAt (p + 256#64) pt.ctrl ⋆ R)) m := by
    have h1 := sep_iff.mpr ⟨mP, mR, hu, hdj, hSub, hR⟩; fperm h1
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ := ffp_box3At_store hI hBox
  have hm8' : (FfpPatchAt p { pt with aabb := bNew } ⋆ R)
      (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m
        i64 (p + 64#64) (BitVec.ofInt 64 bNew.xmin)) i64 (p + 64#64 +
          8#64) (BitVec.ofInt 64 bNew.xmax))
        i64 (p + 64#64 + 16#64) (BitVec.ofInt 64 bNew.ymin)) i64 (p + 64#64 +
          24#64) (BitVec.ofInt 64 bNew.ymax))
        i64 (p + 64#64 + 32#64) (BitVec.ofInt 64 bNew.zmin)) i64 (p + 64#64 +
          40#64) (BitVec.ofInt 64 bNew.zmax))
        i64 (p + 64#64 + 48#64) (BitVec.ofInt 64 bNew.scaleDen)) i64 (p + 64#64 +
          56#64) (BitVec.ofInt 64 bNew.pad)) := by
    obtain ⟨mNewP, mNewR, hu', hdj', hSub', hR'⟩ := sep_iff.mp (by
      fperm hm8 : ((FfpPatchHdrAt p pt.degU pt.degV pt.patchId pt.nKnotsU pt.nKnotsV
        pt.seamFlags pt.pad0 pt.pad1 ⋆
       FfpBox3At (p + 64#64) bNew ⋆
       FfpKnotsAt (p + 128#64) pt.knotsU ⋆
       FfpKnotsAt (p + 192#64) pt.knotsV ⋆
       FfpRatPt3ArrayAt (p + 256#64) pt.ctrl) ⋆ R) _)
    exact sep_iff.mpr ⟨mNewP, mNewR, hu', hdj', ⟨hCtrlLen, hSub'⟩, hR'⟩
  exact hCont _ rfl ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 _ rfl hm8'

/-- 8. WP proof for `brep_ffp_compute_patch_aabb`. -/
public theorem brep_ffp_compute_patch_aabb_wp (Γ : Env)
    (hFloor : Γ.Has "brep_ffp_floor_div" brepFfpFloorDivSpec)
    (hCeil : Γ.Has "brep_ffp_ceil_div" brepFfpCeilDivSpec) :
    ∀ xs m Q X, brepFfpComputePatchAabbSpec xs m Q X →
      Func.wp Γ brep_ffp_compute_patch_aabb.body xs m Q X := by
  dsimp only [brep_ffp_compute_patch_aabb]
  rintro ⟨pPtr, ⟨⟩⟩ m Q X ⟨pt, R, hm, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  obtain ⟨hdu64, hdv64, hKuLen, hKvLen, hCtrlLen, ldu, ldv, hCtrlRo⟩ := ffp_patchAt_unpack hm
  have hMem : FfpHoldQ ((FfpPatchAt pPtr pt ⋆ R) m) := ⟨hm⟩
  have hFail6 : ¬ FfpPatchValid pt → Q (6#64, ()) m := fun hNot =>
    hQ.val 6#64 m (Or.inr rfl) (ffp_fail6_iff hNot)
      (fun h => absurd h (by decide)) (fun _ => hMem.val)
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h3N : (3 : BitVec 64).toNat = 3 := rfl
  unfold Func.wp brep_ffp_compute_patch_aabb_body
  apply ffp_wp_load64 ldu
  apply ffp_wp_add; apply ffp_wp_load64 ldv
  apply ffp_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hdu64, h1N] at h
    exact hFail6 (fun hv => by have := hv.1; omega)
  intro hdu1'; dsimp only [Arg.val] at hdu1'; rw [ffp_bv64_ofNat_toNat hdu64, h1N] at hdu1'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hdu64, h3N] at h
    exact hFail6 (fun hv => by have := hv.2.1; omega)
  intro hdu3'; dsimp only [Arg.val] at hdu3'; rw [ffp_bv64_ofNat_toNat hdu64, h3N] at hdu3'
  apply ffp_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hdv64, h1N] at h
    exact hFail6 (fun hv => by have := hv.2.2.1; omega)
  intro hdv1'; dsimp only [Arg.val] at hdv1'; rw [ffp_bv64_ofNat_toNat hdv64, h1N] at hdv1'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hdv64, h3N] at h
    exact hFail6 (fun hv => by have := hv.2.2.2.1; omega)
  intro hdv3'; dsimp only [Arg.val] at hdv3'; rw [ffp_bv64_ofNat_toNat hdv64, h3N] at hdv3'
  have hduLo : 1 ≤ pt.degU := by omega
  have hduHi : pt.degU ≤ 3 := by omega
  have hdvLo : 1 ≤ pt.degV := by omega
  have hdvHi : pt.degV ≤ 3 := by omega
  let BoxMatch (pts : List FfpRatPt3) (xminBv xmaxBv yminBv ymaxBv zminBv zmaxBv firstBv : BitVec
    64) : Prop :=
    match ffpBoxAcc pts with
    | none => firstBv = 1#64
    | some b => firstBv = 0#64 ∧
        xminBv = BitVec.ofInt 64 b.xmin ∧ xmaxBv = BitVec.ofInt 64 b.xmax ∧
        yminBv = BitVec.ofInt 64 b.ymin ∧ ymaxBv = BitVec.ofInt 64 b.ymax ∧
        zminBv = BitVec.ofInt 64 b.zmin ∧ zmaxBv = BitVec.ofInt 64 b.zmax
  let OuterInv : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64] → Mem 64 → Prop :=
    fun (xminBv, xmaxBv, yminBv, ymaxBv, zminBv, zmaxBv, firstBv, iBv, ()) m' =>
      m = m' ∧ iBv.toNat ≤ pt.degU + 1 ∧
      (∀ i' j', i' < iBv.toNat → j' ≤ pt.degV → FfpPatchPtValid (ffpCtrlAt pt.ctrl i' j')) ∧
      BoxMatch ((ffpActivePairsUpTo pt.degV iBv.toNat 0).map fun ij => ffpCtrlAt pt.ctrl ij.1 ij.2)
        xminBv xmaxBv yminBv ymaxBv zminBv zmaxBv firstBv
  let OuterRank : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64] → Nat :=
    fun (_, _, _, _, _, _, _, iBv, ()) => pt.degU + 1 - iBv.toNat
  apply wp_while_record_mem (proj := id) (μ := OuterRank) (Inv := OuterInv)
  · intro J hJ; exact hJ _ m ⟨rfl, by simp, fun i' _ hi' => by simp at hi', rfl⟩
  rintro Jout ⟨xminBv, xmaxBv, yminBv, ymaxBv, zminBv, zmaxBv, firstBv, iBv, ⟨⟩⟩ m'
    ⟨rfl, hiLe, hPrevI, hBoxI⟩ hJout
  dsimp only [id, Blocks.get]
  apply ffp_wp_jnz_ule
  · intro hiLeDu
    dsimp only [Arg.val] at hiLeDu
    rw [ffp_bv64_ofNat_toNat hdu64] at hiLeDu
    let InnerInv : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64] → Mem 64 → Prop :=
      fun (x0, x1, y0, y1, z0, z1, f0, jBv, ()) m'' =>
        m = m'' ∧ jBv.toNat ≤ pt.degV + 1 ∧
        (∀ j', j' < jBv.toNat → FfpPatchPtValid (ffpCtrlAt pt.ctrl iBv.toNat j')) ∧
        BoxMatch ((ffpActivePairsUpTo pt.degV iBv.toNat jBv.toNat).map fun ij => ffpCtrlAt pt.ctrl
          ij.1 ij.2)
          x0 x1 y0 y1 z0 z1 f0
    let InnerRank : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64] → Nat :=
      fun (_, _, _, _, _, _, _, jBv, ()) => pt.degV + 1 - jBv.toNat
    apply wp_while_record_mem (proj := id) (μ := InnerRank) (Inv := InnerInv)
    · intro J hJ; exact hJ _ m ⟨rfl, by simp, fun j' hj' => by simp at hj', hBoxI⟩
    rintro Jin ⟨x0, x1, y0, y1, z0, z1, f0, jBv, ⟨⟩⟩ m''
      ⟨rfl, hjLe, hPrevJ, hBoxJ⟩ hJin
    dsimp only [id, Blocks.get]
    apply ffp_wp_jnz_ule
    · intro hjLeDv
      dsimp only [Arg.val] at hjLeDv
      rw [ffp_bv64_ofNat_toNat hdv64] at hjLeDv
      have hIdxLt : iBv.toNat * 4 + jBv.toNat < pt.ctrl.length := by omega
      let q := pt.ctrl[iBv.toNat * 4 + jBv.toNat]'hIdxLt
      have hqEq : ffpCtrlAt pt.ctrl iBv.toNat jBv.toNat = q :=
        ffp_getD_eq pt.ctrl hIdxLt
      rcases hCtrlRo (iBv.toNat * 4 + jBv.toNat) hIdxLt with ⟨hqI, lwx, lwy, lwz, lw⟩
      have hAddr : pPtr + 256 + (iBv * 4 + jBv) * 32 =
          pPtr + 256#64 + BitVec.ofNat 64 (32 * (iBv.toNat * 4 + jBv.toNat)) := by
        have h256 : (256 : BitVec 64) = 256#64 := rfl
        rw [h256]; congr 1; apply BitVec.eq_of_toNat_eq
        have h4 : (4 : BitVec 64).toNat = 4 := rfl
        have h32 : (32 : BitVec 64).toNat = 32 := rfl
        rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, h4, h32,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega
      have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c := fun _ _ _ h => congrArg (· + _) h
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at hAddr lwx
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at (hOff _ _ 8#64 hAddr) lwy
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at (hOff _ _ 16#64 hAddr) lwz
      repeat (first | apply ffp_wp_add | apply ffp_wp_sub | apply ffp_wp_mul)
      apply ffp_wp_load64_at (hOff _ _ 24#64 hAddr) lw
      apply ffp_wp_sub
      apply ffp_wp_jnz_uge
      · intro hBad
        dsimp only [Arg.val] at hBad
        have hNotW : ¬ ffpInPosBound q.w ffpPatchWeightMax := by
          intro hOk
          have hOk' : ffpInPosBound q.w ((1048576 : Nat) : Int) := hOk
          have := (ffp_bv64_pos_bound_iff hqI.2.2.2 (by decide) (by decide)).mpr hOk'
          have hB : (1048576 : BitVec 64).toNat = 1048576 := rfl
          have h1 : (1 : BitVec 64) = 1#64 := rfl
          rw [hB, h1] at hBad; omega
        exact hFail6 (fun hv => hNotW (by rw [← hqEq]; exact (hv.2.2.2.2.2.2.2 _ _ hiLeDu
          hjLeDv).1))
      intro hWOk'
      dsimp only [Arg.val] at hWOk'
      have hWOk : ffpInPosBound q.w ffpPatchWeightMax := by
        have hB : (1048576 : BitVec 64).toNat = 1048576 := rfl
        have h1 : (1 : BitVec 64) = 1#64 := rfl
        rw [hB, h1] at hWOk'
        exact (ffp_bv64_pos_bound_iff (B := 1048576) hqI.2.2.2 (by decide) (by decide)).mp (by
          omega)
      have hChkCoord : ∀ (c : Int), ffpInI64 c →
          ((BitVec.ofInt 64 c + 1073741824).toNat > (2147483648 : BitVec 64).toNat →
            ¬ ffpInBound c ffpPatchCoordBound) ∧
          (¬ (2147483648 : BitVec 64).toNat < (BitVec.ofInt 64 c + 1073741824).toNat →
            ffpInBound c ffpPatchCoordBound) := fun c hcI => by
        have hS : (2147483648 : BitVec 64) = BitVec.ofNat 64 (2 * 1073741824) := rfl
        have hB : (1073741824 : BitVec 64) = BitVec.ofNat 64 1073741824 := rfl
        constructor
        · intro hgt; rw [BitVec.toNat_add, hB, hS] at hgt
          exact ffp_bv64_range_fail hcI (by decide) rfl hgt
        intro hle; rw [BitVec.toNat_add, hB, hS] at hle
        exact ffp_bv64_range_ok hcI (by decide) rfl hle
      apply ffp_wp_add; apply ffp_wp_jnz_ugt
      · intro hBad; dsimp only [Arg.val] at hBad
        exact hFail6 (fun hv => (hChkCoord q.wx hqI.1).1 hBad
          (by rw [← hqEq]; exact (hv.2.2.2.2.2.2.2 _ _ hiLeDu hjLeDv).2.1))
      intro hxOk'; dsimp only [Arg.val] at hxOk'
      have hxOk := (hChkCoord q.wx hqI.1).2 hxOk'
      apply ffp_wp_add; apply ffp_wp_jnz_ugt
      · intro hBad; dsimp only [Arg.val] at hBad
        exact hFail6 (fun hv => (hChkCoord q.wy hqI.2.1).1 hBad
          (by rw [← hqEq]; exact (hv.2.2.2.2.2.2.2 _ _ hiLeDu hjLeDv).2.2.1))
      intro hyOk'; dsimp only [Arg.val] at hyOk'
      have hyOk := (hChkCoord q.wy hqI.2.1).2 hyOk'
      apply ffp_wp_add; apply ffp_wp_jnz_ugt
      · intro hBad; dsimp only [Arg.val] at hBad
        exact hFail6 (fun hv => (hChkCoord q.wz hqI.2.2.1).1 hBad
          (by rw [← hqEq]; exact (hv.2.2.2.2.2.2.2 _ _ hiLeDu hjLeDv).2.2.2))
      intro hzOk'; dsimp only [Arg.val] at hzOk'
      have hzOk := (hChkCoord q.wz hqI.2.2.1).2 hzOk'
      have hqVal : FfpPatchPtValid q := ⟨hWOk, hxOk, hyOk, hzOk⟩
      have hwToNat : (BitVec.ofInt 64 q.w).toNat = q.w.toNat :=
        ffp_bv64_ofInt_toNat_nonneg (by have := hWOk.1; omega)
          (by have := hWOk.2; unfold ffpPatchWeightMax at *; omega)
      have hdPos : 1 ≤ q.w.toNat := by have := hWOk.1; omega
      have hdHi : q.w.toNat ≤ 2 ^ 30 := by
        have := hWOk.2; unfold ffpPatchWeightMax at *; omega
      have hToIntX := ffp_bv64_ofInt_toInt hqI.1
      have hToIntY := ffp_bv64_ofInt_toInt hqI.2.1
      have hToIntZ := ffp_bv64_ofInt_toInt hqI.2.2.1
      have hCoord60 : ∀ v : Int, ffpInBound v ffpPatchCoordBound →
          -(2 ^ 60 : Int) ≤ v ∧ v ≤ (2 ^ 60 : Int) := fun v hv => by
        unfold ffpInBound ffpPatchCoordBound at hv; omega
      -- 6 floor/ceil calls
      apply ffp_wp_call2_vv hFloor
      refine ⟨by rw [hToIntX]; exact (hCoord60 _ hxOk).1,
        by rw [hToIntX]; exact (hCoord60 _ hxOk).2,
        by rw [hwToNat]; exact hdPos, by rw [hwToNat]; exact hdHi, ?_⟩
      rw [hToIntX, hwToNat]
      apply ffp_wp_call2_vv hCeil
      refine ⟨by rw [hToIntX]; exact (hCoord60 _ hxOk).1,
        by rw [hToIntX]; exact (hCoord60 _ hxOk).2,
        by rw [hwToNat]; exact hdPos, by rw [hwToNat]; exact hdHi, ?_⟩
      rw [hToIntX, hwToNat]
      apply ffp_wp_call2_vv hFloor
      refine ⟨by rw [hToIntY]; exact (hCoord60 _ hyOk).1,
        by rw [hToIntY]; exact (hCoord60 _ hyOk).2,
        by rw [hwToNat]; exact hdPos, by rw [hwToNat]; exact hdHi, ?_⟩
      rw [hToIntY, hwToNat]
      apply ffp_wp_call2_vv hCeil
      refine ⟨by rw [hToIntY]; exact (hCoord60 _ hyOk).1,
        by rw [hToIntY]; exact (hCoord60 _ hyOk).2,
        by rw [hwToNat]; exact hdPos, by rw [hwToNat]; exact hdHi, ?_⟩
      rw [hToIntY, hwToNat]
      apply ffp_wp_call2_vv hFloor
      refine ⟨by rw [hToIntZ]; exact (hCoord60 _ hzOk).1,
        by rw [hToIntZ]; exact (hCoord60 _ hzOk).2,
        by rw [hwToNat]; exact hdPos, by rw [hwToNat]; exact hdHi, ?_⟩
      rw [hToIntZ, hwToNat]
      apply ffp_wp_call2_vv hCeil
      refine ⟨by rw [hToIntZ]; exact (hCoord60 _ hzOk).1,
        by rw [hToIntZ]; exact (hCoord60 _ hzOk).2,
        by rw [hwToNat]; exact hdPos, by rw [hwToNat]; exact hdHi, ?_⟩
      rw [hToIntZ, hwToNat]
      -- Join for if (first != 0) ... else ...
      let ptsNow := (ffpActivePairsUpTo pt.degV iBv.toNat jBv.toNat).map fun ij =>
        ffpCtrlAt pt.ctrl ij.1 ij.2
      let ptsNext := (ffpActivePairsUpTo pt.degV iBv.toNat (jBv.toNat + 1)).map fun ij =>
        ffpCtrlAt pt.ctrl ij.1 ij.2
      have hPtsSnoc : ptsNext = ptsNow ++ [q] := by
        dsimp only [ptsNext, ptsNow]
        rw [ffpActivePairsUpTo_succ_j, List.map_append, List.map_singleton, hqEq]
      apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64])
        (P := fun (nx0, nx1, ny0, ny1, nz0, nz1, nf, ()) m3 =>
          m = m3 ∧ BoxMatch ptsNext nx0 nx1 ny0 ny1 nz0 nz1 nf)
      · rintro _ ⟨nx0, nx1, ny0, ny1, nz0, nz1, nf, ⟨⟩⟩ m3 ⟨rfl, hBoxNext⟩
        dsimp only [Blocks.get]
        apply ffp_wp_add_vi
        have hj1 : (jBv + 1).toNat = jBv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine hJin _ m (by dsimp only [InnerRank, vals, Arg.val]; omega)
          ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun j' hj' => ?_,
            by dsimp only [vals, Arg.val]; rw [hj1]; exact hBoxNext⟩
        dsimp only [vals, Arg.val] at hj'
        by_cases hlt : j' < jBv.toNat
        · exact hPrevJ j' hlt
        have heq : j' = jBv.toNat := by omega
        subst heq; rw [hqEq]; exact hqVal
      intro Jupd hJupd
      apply ffp_wp_jnz_ne
      · intro hfNe0
        dsimp only [Arg.val] at hfNe0
        cases hAcc : ffpBoxAcc ptsNow with
        | none =>
          apply hJupd _ m
          refine ⟨rfl, ?_⟩
          dsimp only [BoxMatch, vals, Arg.val]
          rw [hPtsSnoc, ffpBoxAcc_snoc, hAcc]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | some b =>
          dsimp only [BoxMatch] at hBoxJ; rw [hAcc] at hBoxJ
          exact absurd hBoxJ.1 hfNe0
      intro hfEq0
      dsimp only [Arg.val] at hfEq0
      cases hAcc : ffpBoxAcc ptsNow with
      | none =>
        dsimp only [BoxMatch] at hBoxJ; rw [hAcc] at hBoxJ
        have : (1#64 : BitVec 64) = 0#64 := hBoxJ.symm.trans hfEq0
        exact absurd this (by decide)
      | some b =>
        dsimp only [BoxMatch] at hBoxJ; rw [hAcc] at hBoxJ
        rcases hBoxJ with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hAllPrev : ∀ p ∈ ptsNow, FfpPatchPtValid p := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨⟨i', j'⟩, hmem, rfl⟩
          unfold ffpActivePairsUpTo at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · rcases List.mem_flatMap.mp h1 with ⟨i0, hi0, h1'⟩
            rcases List.mem_map.mp h1' with ⟨j0, hj0, heq⟩
            injection heq with hiEq hjEq; subst hiEq hjEq
            exact hPrevI i0 j0 (List.mem_range.mp hi0) (by have := List.mem_range.mp hj0; omega)
          rcases List.mem_map.mp h2 with ⟨j0, hj0, heq⟩
          injection heq with hiEq hjEq; subst hiEq hjEq
          exact hPrevJ j0 (List.mem_range.mp hj0)
        have hbI := ffp_boxAcc_inI64 hAllPrev hAcc
        have hxloI : ffpInI64 (ffpFloorDiv q.wx q.w.toNat) := by
          have := ffp_floorDiv_bnd hxOk hdPos; unfold ffpInI64; omega
        have hxhiI : ffpInI64 (ffpCeilDiv q.wx q.w.toNat) := by
          have := ffp_ceilDiv_bnd hxOk hdPos; unfold ffpInI64; omega
        have hyloI : ffpInI64 (ffpFloorDiv q.wy q.w.toNat) := by
          have := ffp_floorDiv_bnd hyOk hdPos; unfold ffpInI64; omega
        have hyhiI : ffpInI64 (ffpCeilDiv q.wy q.w.toNat) := by
          have := ffp_ceilDiv_bnd hyOk hdPos; unfold ffpInI64; omega
        have hzloI : ffpInI64 (ffpFloorDiv q.wz q.w.toNat) := by
          have := ffp_floorDiv_bnd hzOk hdPos; unfold ffpInI64; omega
        have hzhiI : ffpInI64 (ffpCeilDiv q.wz q.w.toNat) := by
          have := ffp_ceilDiv_bnd hzOk hdPos; unfold ffpInI64; omega
        apply ffp_wp_min_join hxloI hbI.1
        apply ffp_wp_max_join hxhiI hbI.2.1
        apply ffp_wp_min_join hyloI hbI.2.2.1
        apply ffp_wp_max_join hyhiI hbI.2.2.2.1
        apply ffp_wp_min_join hzloI hbI.2.2.2.2.1
        apply ffp_wp_max_join hzhiI hbI.2.2.2.2.2.1
        apply hJupd _ m
        refine ⟨rfl, ?_⟩
        dsimp only [BoxMatch, vals, Arg.val]
        rw [hPtsSnoc, ffpBoxAcc_snoc, hAcc]
        exact ⟨hfEq0, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro hjDone
    dsimp only [Arg.val] at hjDone
    rw [ffp_bv64_ofNat_toNat hdv64] at hjDone
    have hjEq : jBv.toNat = pt.degV + 1 := by omega
    apply ffp_wp_add_vi
    have hi1 : (iBv + 1).toNat = iBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine hJout _ m (by dsimp only [OuterRank, vals, Arg.val]; omega)
      ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun i' j' hi' hj' => ?_, ?_⟩
    · dsimp only [vals, Arg.val] at hi'
      by_cases hlt : i' < iBv.toNat
      · exact hPrevI i' j' hlt hj'
      have heq : i' = iBv.toNat := by omega
      subst heq; exact hPrevJ j' (by omega)
    dsimp only [vals, Arg.val]; rw [hi1, ffpActivePairsUpTo_succ_i, ← hjEq]; exact hBoxJ
  intro hiDone
  dsimp only [Arg.val] at hiDone
  rw [ffp_bv64_ofNat_toNat hdu64] at hiDone
  have hiEq : iBv.toNat = pt.degU + 1 := by omega
  have hPtValid : FfpPatchValid pt :=
    ⟨hduLo, hduHi, hdvLo, hdvHi, hKuLen, hKvLen, hCtrlLen,
      fun i' j' hi' hj' => hPrevI i' j' (by omega) hj'⟩
  have hAccFull : ffpBoxAcc ((ffpActivePairsUpTo pt.degV iBv.toNat 0).map fun ij =>
      ffpCtrlAt pt.ctrl ij.1 ij.2) = some (ffpComputePatchAabb pt) := by
    rw [hiEq, ffpActivePairsUpTo_full]; exact ffpBoxAcc_activeCtrls pt
  dsimp only [BoxMatch] at hBoxI
  rw [hAccFull] at hBoxI
  rcases hBoxI with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAllAct : ∀ p ∈ ffpActiveCtrls pt, FfpPatchPtValid p := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨⟨i', j'⟩, hmem, rfl⟩
    unfold ffpActivePairs at hmem
    rcases List.mem_flatMap.mp hmem with ⟨i0, hi0, h1'⟩
    rcases List.mem_map.mp h1' with ⟨j0, hj0, heq⟩
    injection heq with hiEq' hjEq'; subst hiEq' hjEq'
    exact hPtValid.2.2.2.2.2.2.2 i0 j0
      (by have := List.mem_range.mp hi0; omega)
      (by have := List.mem_range.mp hj0; omega)
  have hAabbI : FfpBox3InI64 (ffpComputePatchAabb pt) :=
    ffp_boxAcc_inI64 hAllAct (ffpBoxAcc_activeCtrls pt)
  have hScale1 : (ffpComputePatchAabb pt).scaleDen = 1 := by
    unfold ffpComputePatchAabb
    cases h : ffpActiveCtrls pt with
    | nil => rfl
    | cons q0 rest =>
      have : ∀ (rs : List FfpRatPt3) (acc : FfpBox3), acc.scaleDen = 1 →
          (ffpBoxOfCtrlsAux rs acc).scaleDen = 1 := fun rs => by
        induction rs with
        | nil => intro _ ha; exact ha
        | cons _ tl ih => intro _ _; exact ih _ rfl
      exact this rest _ rfl
  have hPad0 : (ffpComputePatchAabb pt).pad = 0 := by
    unfold ffpComputePatchAabb
    cases h : ffpActiveCtrls pt with
    | nil => rfl
    | cons q0 rest =>
      have : ∀ (rs : List FfpRatPt3) (acc : FfpBox3), acc.pad = 0 →
          (ffpBoxOfCtrlsAux rs acc).pad = 0 := fun rs => by
        induction rs with
        | nil => intro _ ha; exact ha
        | cons _ tl ih => intro _ _; exact ih _ rfl
      exact this rest _ rfl
  apply ffp_patchAt_store_aabb_cont (ffpComputePatchAabb pt) hAabbI hMem.val
  intro b0 hb0 ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 m8 hm8Eq hm8
  have hA : ∀ (k : Nat), pPtr + BitVec.ofNat 64 (64 + k) = b0 + BitVec.ofNat 64 k := fun k => by
    rw [hb0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  apply ffp_wp_add; apply ffp_wp_store64_at rfl hb0.symm ok0
  apply ffp_wp_add; apply ffp_wp_store64_at rfl (hA 8) ok1
  apply ffp_wp_add; apply ffp_wp_store64_at rfl (hA 16) ok2
  apply ffp_wp_add; apply ffp_wp_store64_at rfl (hA 24) ok3
  apply ffp_wp_add; apply ffp_wp_store64_at rfl (hA 32) ok4
  apply ffp_wp_add; apply ffp_wp_store64_at rfl (hA 40) ok5
  apply ffp_wp_add
  apply ffp_wp_store64_imm_at (show (1 : BitVec 64) =
    BitVec.ofInt 64 (ffpComputePatchAabb pt).scaleDen by rw [hScale1]; rfl) (hA 48) ok6
  apply ffp_wp_add
  apply ffp_wp_store64_imm_at (show (0 : BitVec 64) =
    BitVec.ofInt 64 (ffpComputePatchAabb pt).pad by rw [hPad0]; rfl) (hA 56) ok7
  rw [← hm8Eq]
  exact hQ.val 1#64 m8 (Or.inl rfl) ⟨fun _ => hPtValid, fun _ => rfl⟩
    (fun _ => hm8) (fun h => absurd rfl h)

#assert_std3 brep_ffp_compute_patch_aabb_wp

#assert_std3 ffp_ratPt3ArrayAt_split_at
#assert_std3 ffp_ratPt3ArrayAt_store_at
#assert_std3 ffp_box3At_store
#assert_std3 ffp_loftInRoAt_frame
#assert_std3 ffp_ratPt3RoArrayAt_frame
#assert_std3 ffp_pipeInRoAt_frame
#assert_std3 ffp_frameRoArrayAt_frame
#assert_std3 ffp_ratPt2RoArrayAt_frame
#assert_std3 ffp_wp_add_vv
#assert_std3 ffp_wp_add_vi
#assert_std3 ffp_wp_sub_vv
#assert_std3 ffp_wp_sub_vi
#assert_std3 ffp_wp_mul_vv
#assert_std3 ffp_wp_mul_vi
#assert_std3 ffp_wp_mul_iv
#assert_std3 ffp_wp_call2_vv
#assert_std3 ffp_wp_call
#assert_std3 ffp_wp_add
#assert_std3 ffp_wp_sub
#assert_std3 ffp_wp_mul
#assert_std3 ffp_wp_jnz_eq
#assert_std3 ffp_wp_jnz_slt
#assert_std3 ffp_wp_jnz_ugt
#assert_std3 ffp_wp_jnz_ult
#assert_std3 ffp_wp_jnz_ne
#assert_std3 ffp_wp_jnz_uge
#assert_std3 ffp_wp_jnz_ule
#assert_std3 ffp_wp_jnz_sgt
#assert_std3 ffp_wp_or
#assert_std3 ffp_wp_store64_imm_at
#assert_std3 ffp_wp_load64_at
#assert_std3 ffp_wp_store64_at
#assert_std3 ffp_ratPt3ArrayAt_store_cont
#assert_std3 ffp_wp_min_join
#assert_std3 ffp_wp_max_join
#assert_std3 ffpActivePairsUpTo
#assert_std3 ffpActivePairsUpTo_zero
#assert_std3 ffpActivePairsUpTo_succ_j
#assert_std3 ffpActivePairsUpTo_succ_i
#assert_std3 ffpActivePairsUpTo_full
#assert_std3 ffpSingleBox
#assert_std3 ffpMergeBox
#assert_std3 ffpBoxAcc
#assert_std3 ffpBoxAcc_snoc
#assert_std3 ffpBoxAcc_activeCtrls
#assert_std3 ffp_floorDiv_bnd
#assert_std3 ffp_ceilDiv_bnd
#assert_std3 ffp_boxAcc_inI64
#assert_std3 ffp_patchAt_unpack
#assert_std3 ffp_patchAt_store_aabb_cont

end LeanQbe.T.Examples.BRep.Proofs
