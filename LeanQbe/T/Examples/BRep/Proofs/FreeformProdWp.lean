/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.FreeformProd
public import LeanQbe.T.Examples.BRep.Spec.FreeformProd
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdMath
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdColWp
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdSurfWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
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
# FrameCalc V2.10 Pipe Sweep, Evaluator WP Proofs & Closed `brepFreeformProdUnit`
  (`BRep/Proofs/FreeformProdWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) WP proofs for top-level
exports `13`–`14` plus closed `brepFreeformProdUnit : QbeUnit` (`14` pure-GPR fns, `0` externs,
`0` exits, dual-arch `Amd64` + `Arm64` `byteSem` ready):
13. `brep_ffp_pipe_sweep_frames_wp`
14. `brep_ffp_eval_bezier_surf_box_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.FreeformProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Evaluator Helpers & Export 4 (`brep_ffp_eval_bezier_surf_box_wp`) -/

private theorem ffp_wp_getD_eq {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem ffp_patchRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {pt : FfpPatch}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpPatchRoAt p pt mR) : FfpPatchRoAt p pt m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, l0, l1, hBox, hCtrl⟩
  rcases hBox with ⟨hbI, b0, b1, b2, b3, b4, b5, b6, b7⟩
  refine ⟨h0, h1, h2, h3, h4, loadVal_frame hEq l0, loadVal_frame hEq l1,
    ⟨hbI, loadVal_frame hEq b0, loadVal_frame hEq b1, loadVal_frame hEq b2, loadVal_frame hEq b3,
     loadVal_frame hEq b4, loadVal_frame hEq b5, loadVal_frame hEq b6, loadVal_frame hEq b7⟩,
    ⟨hCtrl.1, fun i hi => ?_⟩⟩
  rcases hCtrl.2 i hi with ⟨hqI, q0, q1, q2, q3⟩
  exact ⟨hqI, loadVal_frame hEq q0, loadVal_frame hEq q1, loadVal_frame hEq q2,
    loadVal_frame hEq q3⟩

private theorem ffp_evalInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {inp : FfpEvalInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → FfpEvalInRoAt p inp mR) : FfpEvalInRoAt p inp m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, l0, l1, l2, l3, l4, l5⟩
  exact ⟨h0, h1, h2, h3, h4, h5, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5⟩

private theorem ffp_evalOutSlot_store_cont {p : BitVec 64} (o : FfpEvalOutModel)
    (hPtI : FfpRatPt3InI64 o.pt) (hBoxI : FfpBox3InI64 o.computedAabb)
    {R : Mem 64 → Prop} {m : Mem 64} {P : Mem 64 → Prop}
    (hm : (FfpEvalOutSlot p ⋆ R) m)
    (hCont :
      storeOk m i64 p →
      storeOk (storeMem m i64 p (BitVec.ofInt 64 o.pt.wx)) i64 (p + 8#64) →
      storeOk (storeMem (storeMem m i64 p (BitVec.ofInt 64 o.pt.wx)) i64 (p + 8#64)
        (BitVec.ofInt 64 o.pt.wy)) i64 (p + 16#64) →
      storeOk (storeMem (storeMem (storeMem m i64 p (BitVec.ofInt 64 o.pt.wx)) i64 (p + 8#64)
        (BitVec.ofInt 64 o.pt.wy)) i64 (p + 16#64) (BitVec.ofInt 64 o.pt.wz)) i64 (p + 24#64) →
      ∀ (m4 : Mem 64), m4 =
        storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofInt 64 o.pt.wx))
        i64 (p + 8#64) (BitVec.ofInt 64 o.pt.wy)) i64 (p + 16#64) (BitVec.ofInt 64 o.pt.wz))
        i64 (p + 24#64) (BitVec.ofInt 64 o.pt.w) →
      storeOk m4 i64 (p + 32#64) →
      storeOk (storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 o.computedAabb.xmin)) i64 (p + 32#64 +
        8#64) →
      storeOk (storeMem (storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 o.computedAabb.xmin))
        i64 (p + 32#64 + 8#64) (BitVec.ofInt 64 o.computedAabb.xmax)) i64 (p + 32#64 + 16#64) →
      storeOk (storeMem (storeMem (storeMem m4 i64 (p +
        32#64) (BitVec.ofInt 64 o.computedAabb.xmin))
        i64 (p + 32#64 + 8#64) (BitVec.ofInt 64 o.computedAabb.xmax))
        i64 (p + 32#64 + 16#64) (BitVec.ofInt 64 o.computedAabb.ymin)) i64 (p + 32#64 + 24#64) →
      storeOk (storeMem (storeMem (storeMem (storeMem m4 i64 (p +
        32#64) (BitVec.ofInt 64 o.computedAabb.xmin))
        i64 (p + 32#64 + 8#64) (BitVec.ofInt 64 o.computedAabb.xmax))
        i64 (p + 32#64 + 16#64) (BitVec.ofInt 64 o.computedAabb.ymin))
        i64 (p + 32#64 + 24#64) (BitVec.ofInt 64 o.computedAabb.ymax)) i64 (p + 32#64 + 32#64) →
      storeOk (storeMem (storeMem (storeMem (storeMem (storeMem m4 i64 (p +
        32#64) (BitVec.ofInt 64 o.computedAabb.xmin))
        i64 (p + 32#64 + 8#64) (BitVec.ofInt 64 o.computedAabb.xmax))
        i64 (p + 32#64 + 16#64) (BitVec.ofInt 64 o.computedAabb.ymin))
        i64 (p + 32#64 + 24#64) (BitVec.ofInt 64 o.computedAabb.ymax))
        i64 (p + 32#64 + 32#64) (BitVec.ofInt 64 o.computedAabb.zmin)) i64 (p + 32#64 + 40#64) →
      storeOk (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m4 i64 (p +
        32#64) (BitVec.ofInt 64 o.computedAabb.xmin))
        i64 (p + 32#64 + 8#64) (BitVec.ofInt 64 o.computedAabb.xmax))
        i64 (p + 32#64 + 16#64) (BitVec.ofInt 64 o.computedAabb.ymin))
        i64 (p + 32#64 + 24#64) (BitVec.ofInt 64 o.computedAabb.ymax))
        i64 (p + 32#64 + 32#64) (BitVec.ofInt 64 o.computedAabb.zmin))
        i64 (p + 32#64 + 40#64) (BitVec.ofInt 64 o.computedAabb.zmax)) i64 (p + 32#64 + 48#64) →
      storeOk (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m4 i64 (p +
        32#64) (BitVec.ofInt 64 o.computedAabb.xmin))
        i64 (p + 32#64 + 8#64) (BitVec.ofInt 64 o.computedAabb.xmax))
        i64 (p + 32#64 + 16#64) (BitVec.ofInt 64 o.computedAabb.ymin))
        i64 (p + 32#64 + 24#64) (BitVec.ofInt 64 o.computedAabb.ymax))
        i64 (p + 32#64 + 32#64) (BitVec.ofInt 64 o.computedAabb.zmin))
        i64 (p + 32#64 + 40#64) (BitVec.ofInt 64 o.computedAabb.zmax))
        i64 (p + 32#64 + 48#64) (BitVec.ofInt 64 o.computedAabb.scaleDen)) i64 (p + 32#64 + 56#64) →
      ∀ (m12 : Mem 64), m12 =
        storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m4
        i64 (p + 32#64) (BitVec.ofInt 64 o.computedAabb.xmin)) i64 (p + 32#64 +
          8#64) (BitVec.ofInt 64 o.computedAabb.xmax))
        i64 (p + 32#64 + 16#64) (BitVec.ofInt 64 o.computedAabb.ymin)) i64 (p + 32#64 +
          24#64) (BitVec.ofInt 64 o.computedAabb.ymax))
        i64 (p + 32#64 + 32#64) (BitVec.ofInt 64 o.computedAabb.zmin)) i64 (p + 32#64 +
          40#64) (BitVec.ofInt 64 o.computedAabb.zmax))
        i64 (p + 32#64 + 48#64) (BitVec.ofInt 64 o.computedAabb.scaleDen)) i64 (p + 32#64 +
          56#64) (BitVec.ofInt 64 o.computedAabb.pad) →
      (FfpEvalOutAt p o ⋆ R) m12 → P m) : P m := by
  unfold FfpEvalOutSlot at hm
  obtain ⟨mPt, mRest, hu, hdj, ⟨ws, hlen, harr⟩, hRest⟩ :=
    sep_iff.mp (by fperm hm : (FfpRatPt3Slot p ⋆ (FfpBox3Slot (p + 32#64) ⋆ R)) m)
  match ws, hlen, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [ffp_array64_four_eq] at harr
    have hInit : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3) ⋆ Eq mRest) m := sep_iff.mpr ⟨mPt, mRest, hu, hdj, harr, rfl⟩
    obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofInt 64 o.pt.wx) (fperm% hInit : (cell64 p _ ⋆ _) m)
    obtain ⟨ok1, hm2⟩ := store_cell64 (BitVec.ofInt 64 o.pt.wy) (fperm% hm1 : (cell64 (p +
      8#64) _ ⋆ _) _)
    obtain ⟨ok2, hm3⟩ := store_cell64 (BitVec.ofInt 64 o.pt.wz) (fperm% hm2 : (cell64 (p +
      16#64) _ ⋆ _) _)
    obtain ⟨ok3, hm4⟩ := store_cell64 (BitVec.ofInt 64 o.pt.w) (fperm% hm3 : (cell64 (p +
      24#64) _ ⋆ _) _)
    let m4 := storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofInt 64 o.pt.wx))
      i64 (p + 8#64) (BitVec.ofInt 64 o.pt.wy)) i64 (p + 16#64) (BitVec.ofInt 64 o.pt.wz))
      i64 (p + 24#64) (BitVec.ofInt 64 o.pt.w)
    obtain ⟨mPtN, mRest', hu', hdj', hCellsPt, hR'⟩ := sep_iff.mp (by
      fperm hm4 : ((cell64 p (BitVec.ofInt 64 o.pt.wx) ⋆
        cell64 (p + 8#64) (BitVec.ofInt 64 o.pt.wy) ⋆
        cell64 (p + 16#64) (BitVec.ofInt 64 o.pt.wz) ⋆
          cell64 (p + 24#64) (BitVec.ofInt 64 o.pt.w)) ⋆
        Eq mRest) m4)
    subst hR'
    have hPtN : FfpRatPt3At p o.pt mPtN := ⟨hPtI, by rw [ffp_array64_four_eq]; exact hCellsPt⟩
    have hMid : (FfpBox3Slot (p + 32#64) ⋆ (FfpRatPt3At p o.pt ⋆ R)) m4 := by
      have h1 := sep_iff.mpr ⟨mPtN, mRest, hu', hdj', hPtN, hRest⟩
      fperm h1
    obtain ⟨mB, mRest2, hu2, hdj2, ⟨bs, hblen, hbarr⟩, hRest2⟩ := sep_iff.mp hMid
    match bs, hblen, hbarr with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _, hbarr =>
      rw [ffp_array64_eight_eq] at hbarr
      have hInit2 : ((cell64 (p + 32#64) b0 ⋆ cell64 (p + 32#64 + 8#64) b1 ⋆
          cell64 (p + 32#64 + 16#64) b2 ⋆ cell64 (p + 32#64 + 24#64) b3 ⋆
          cell64 (p + 32#64 + 32#64) b4 ⋆ cell64 (p + 32#64 + 40#64) b5 ⋆
          cell64 (p + 32#64 + 48#64) b6 ⋆ cell64 (p + 32#64 + 56#64) b7) ⋆ Eq mRest2) m4 :=
        sep_iff.mpr ⟨mB, mRest2, hu2, hdj2, hbarr, rfl⟩
      obtain ⟨ok4,
        hm5⟩ := store_cell64 (BitVec.ofInt 64 o.computedAabb.xmin) (fperm% hInit2 : (cell64 (p +
          32#64) _ ⋆ _) m4)
      obtain ⟨ok5,
        hm6⟩ := store_cell64 (BitVec.ofInt 64 o.computedAabb.xmax) (fperm% hm5 : (cell64 (p +
          32#64 + 8#64) _ ⋆ _) _)
      obtain ⟨ok6,
        hm7⟩ := store_cell64 (BitVec.ofInt 64 o.computedAabb.ymin) (fperm% hm6 : (cell64 (p +
          32#64 + 16#64) _ ⋆ _) _)
      obtain ⟨ok7,
        hm8⟩ := store_cell64 (BitVec.ofInt 64 o.computedAabb.ymax) (fperm% hm7 : (cell64 (p +
          32#64 + 24#64) _ ⋆ _) _)
      obtain ⟨ok8,
        hm9⟩ := store_cell64 (BitVec.ofInt 64 o.computedAabb.zmin) (fperm% hm8 : (cell64 (p +
          32#64 + 32#64) _ ⋆ _) _)
      obtain ⟨ok9,
        hm10⟩ := store_cell64 (BitVec.ofInt 64 o.computedAabb.zmax) (fperm% hm9 : (cell64 (p +
          32#64 + 40#64) _ ⋆ _) _)
      obtain ⟨ok10,
        hm11⟩ := store_cell64 (BitVec.ofInt 64 o.computedAabb.scaleDen) (fperm% hm10 : (cell64 (p +
          32#64 + 48#64) _ ⋆ _) _)
      obtain ⟨ok11,
        hm12⟩ := store_cell64 (BitVec.ofInt 64 o.computedAabb.pad) (fperm% hm11 : (cell64 (p +
          32#64 + 56#64) _ ⋆ _) _)
      let m12 := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m4
        i64 (p + 32#64) (BitVec.ofInt 64 o.computedAabb.xmin)) i64 (p + 32#64 +
          8#64) (BitVec.ofInt 64 o.computedAabb.xmax))
        i64 (p + 32#64 + 16#64) (BitVec.ofInt 64 o.computedAabb.ymin)) i64 (p + 32#64 +
          24#64) (BitVec.ofInt 64 o.computedAabb.ymax))
        i64 (p + 32#64 + 32#64) (BitVec.ofInt 64 o.computedAabb.zmin)) i64 (p + 32#64 +
          40#64) (BitVec.ofInt 64 o.computedAabb.zmax))
        i64 (p + 32#64 + 48#64) (BitVec.ofInt 64 o.computedAabb.scaleDen)) i64 (p + 32#64 +
          56#64) (BitVec.ofInt 64 o.computedAabb.pad)
      obtain ⟨mBN, mRest2', hu3, hdj3, hCellsB, hR2'⟩ := sep_iff.mp (by
        fperm hm12 : ((cell64 (p + 32#64) (BitVec.ofInt 64 o.computedAabb.xmin) ⋆
          cell64 (p + 32#64 + 8#64) (BitVec.ofInt 64 o.computedAabb.xmax) ⋆
          cell64 (p + 32#64 + 16#64) (BitVec.ofInt 64 o.computedAabb.ymin) ⋆
          cell64 (p + 32#64 + 24#64) (BitVec.ofInt 64 o.computedAabb.ymax) ⋆
          cell64 (p + 32#64 + 32#64) (BitVec.ofInt 64 o.computedAabb.zmin) ⋆
          cell64 (p + 32#64 + 40#64) (BitVec.ofInt 64 o.computedAabb.zmax) ⋆
          cell64 (p + 32#64 + 48#64) (BitVec.ofInt 64 o.computedAabb.scaleDen) ⋆
          cell64 (p + 32#64 + 56#64) (BitVec.ofInt 64 o.computedAabb.pad)) ⋆ Eq mRest2) m12)
      subst hR2'
      have hBN : FfpBox3At (p + 32#64) o.computedAabb mBN :=
        ⟨hBoxI, by rw [ffp_array64_eight_eq]; exact hCellsB⟩
      have hFin : (FfpEvalOutAt p o ⋆ R) m12 := by
        have h1 := sep_iff.mpr ⟨mBN, mRest2, hu3, hdj3, hBN, hRest2⟩
        unfold FfpEvalOutAt; fperm h1
      exact hCont ok0 ok1 ok2 ok3 m4 rfl ok4 ok5 ok6 ok7 ok8 ok9 ok10 ok11 m12 rfl hFin

private def ffpEvalAcc (pt : FfpPatch) (pu qu pv qv : Nat) (pairs : List (Nat × Nat)) : FfpRatPt3 :=
  pairs.foldl (fun acc ij =>
    let q := ffpCtrlAt pt.ctrl ij.1 ij.2
    let bb : Int := ((ffpBernsteinScaled pt.degU ij.1 pu qu *
      ffpBernsteinScaled pt.degV ij.2 pv qv : Nat) : Int)
    { wx := acc.wx + bb * q.wx
      wy := acc.wy + bb * q.wy
      wz := acc.wz + bb * q.wz
      w  := acc.w  + bb * q.w })
    { wx := 0, wy := 0, wz := 0, w := 0 }

private theorem ffpEvalAcc_snoc (pt : FfpPatch) (pu qu pv qv : Nat)
    (pairs : List (Nat × Nat)) (i j : Nat) :
    let acc := ffpEvalAcc pt pu qu pv qv pairs
    let q := ffpCtrlAt pt.ctrl i j
    let bb : Int := ((ffpBernsteinScaled pt.degU i pu qu *
      ffpBernsteinScaled pt.degV j pv qv : Nat) : Int)
    ffpEvalAcc pt pu qu pv qv (pairs ++ [(i, j)]) =
      { wx := acc.wx + bb * q.wx, wy := acc.wy + bb * q.wy
        wz := acc.wz + bb * q.wz, w := acc.w + bb * q.w } := by
  unfold ffpEvalAcc; rw [List.foldl_append]; rfl

private theorem ffp_bernsteinScaled_le {d i p q : Nat}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hi : i ≤ d) (hp : p ≤ q) (hq : q ≤ 32) :
    ffpBernsteinScaled d i p q ≤ 3 * 32 ^ 3 := by
  unfold ffpBernsteinScaled
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp <;> omega
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 : (q - p) * (q - p) ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega); omega
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 : p * (q - p) ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_assoc]; omega
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h1 : p * p ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega); omega
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h1 : (q - p) * (q - p) ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (q - p) * (q - p) * (q - p) ≤ 32 * 32 * 32 := Nat.mul_le_mul h1 (by omega); omega
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h1 : (q - p) * (q - p) ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : p * (q - p) ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 3 * p * (q - p) * (q - p) ≤ 3 * 32 * 32 * 32 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3) (by omega : p ≤ 32)) (by omega : q -
        p ≤ 32)
      exact Nat.mul_le_mul this (by omega)
    omega
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h3 : 3 * p * p * (q - p) ≤ 3 * 32 * 32 * 32 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3) (by omega : p ≤ 32)) (by omega : p ≤
        32)
      exact Nat.mul_le_mul this (by omega)
    omega
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  have h1 : p * p ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : p * p * p ≤ 32 * 32 * 32 := Nat.mul_le_mul h1 (by omega); omega

private theorem ffp_bernsteinScaled_sum_le {d p q : Nat}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hp : p ≤ q) (hq : q ≤ 32) :
    (List.range (d + 1)).foldl (fun s i => s + ffpBernsteinScaled d i p q) 0 ≤ 32 ^ 3 := by
  have hcast : ∀ n : Nat, n ≤ 32 ^ 3 ↔ (n : Int) ≤ (32 ^ 3 : Int) := fun n => by omega
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ffpBernsteinScaled, Nat.reduceEqDiff, ↓reduceIte]; omega
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ffpBernsteinScaled, Nat.reduceEqDiff, ↓reduceIte]
    have hq2 : q * q ≤ 32 * 32 := Nat.mul_le_mul hq hq
    have hid : (q - p) * (q - p) + 2 * p * (q - p) + p * p = q * q := by
      have hpI : (p : Int) ≤ (q : Int) := Int.ofNat_le.mpr hp
      have hs : ((q - p : Nat) : Int) = (q : Int) - (p : Int) := Int.ofNat_sub hp
      have heq : (((q - p) * (q - p) + 2 * p * (q - p) +
        p * p : Nat) : Int) = ((q * q : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, hs]; grind
      exact Int.ofNat.inj heq
    omega
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, ffpBernsteinScaled, Nat.reduceEqDiff, ↓reduceIte]
  have hq3 : q * q * q ≤ 32 * 32 * 32 := Nat.mul_le_mul (Nat.mul_le_mul hq hq) hq
  have hid : (q - p) * (q - p) * (q - p) + 3 * p * (q - p) * (q - p) +
      3 * p * p * (q - p) + p * p * p = q * q * q := by
    have hs : ((q - p : Nat) : Int) = (q : Int) - (p : Int) := Int.ofNat_sub hp
    have heq : (((q - p) * (q - p) * (q - p) + 3 * p * (q - p) * (q - p) +
        3 * p * p * (q - p) + p * p * p : Nat) : Int) = ((q * q * q : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, hs]; grind
    exact Int.ofNat.inj heq
  omega

private theorem ffp_foldl_nat_shift {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun s x => s + f x) a = a + l.foldl (fun s x => s + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x)]; omega

private theorem ffp_evalPatchPt_foldl_bnd (pt : FfpPatch) (pu qu pv qv : Nat)
    (hp : FfpPatchValid pt) (pairs : List (Nat × Nat)) (acc : FfpRatPt3)
    (hMem : ∀ ij ∈ pairs, ij.1 ≤ pt.degU ∧ ij.2 ≤ pt.degV) :
    let fB := fun ij : Nat × Nat =>
      ffpBernsteinScaled pt.degU ij.1 pu qu * ffpBernsteinScaled pt.degV ij.2 pv qv
    let r := pairs.foldl (fun a ij =>
      let q := ffpCtrlAt pt.ctrl ij.1 ij.2
      let bb : Int := (fB ij : Int)
      { wx := a.wx + bb * q.wx, wy := a.wy + bb * q.wy
        wz := a.wz + bb * q.wz, w := a.w + bb * q.w }) acc
    let S : Int := ((pairs.foldl (fun s ij => s + fB ij) 0 : Nat) : Int)
    acc.wx - S * (2 ^ 30 : Int) ≤ r.wx ∧ r.wx ≤ acc.wx + S * (2 ^ 30 : Int) ∧
    acc.wy - S * (2 ^ 30 : Int) ≤ r.wy ∧ r.wy ≤ acc.wy + S * (2 ^ 30 : Int) ∧
    acc.wz - S * (2 ^ 30 : Int) ≤ r.wz ∧ r.wz ≤ acc.wz + S * (2 ^ 30 : Int) ∧
    acc.w - S * (2 ^ 30 : Int) ≤ r.w ∧ r.w ≤ acc.w + S * (2 ^ 30 : Int) := by
  induction pairs generalizing acc with
  | nil => simp
  | cons ij rest ih =>
    have hij := hMem ij (by simp)
    have hqV := hp.2.2.2.2.2.2.2 ij.1 ij.2 hij.1 hij.2
    let bbN := ffpBernsteinScaled pt.degU ij.1 pu qu * ffpBernsteinScaled pt.degV ij.2 pv qv
    have hMul : ∀ (c : Int), -(2 ^ 30 : Int) ≤ c → c ≤ (2 ^ 30 : Int) →
        -((bbN : Int) * (2 ^ 30 : Int)) ≤ (bbN : Int) * c ∧
        (bbN : Int) * c ≤ (bbN : Int) * (2 ^ 30 : Int) := fun c hc0 hc1 => by
      have h0 : (0 : Int) ≤ (bbN : Int) := Int.natCast_nonneg _
      have h1 := Int.mul_le_mul_of_nonneg_left hc1 h0
      have h2 := Int.mul_le_mul_of_nonneg_left hc0 h0
      rw [Int.mul_neg] at h2; exact ⟨h2, h1⟩
    rcases hqV with ⟨⟨hw1, hw2⟩, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    unfold ffpPatchWeightMax ffpPatchCoordBound at *
    have hx := hMul _ hx1 hx2
    have hy := hMul _ hy1 hy2
    have hz := hMul _ hz1 hz2
    have hw := hMul (ffpCtrlAt pt.ctrl ij.1 ij.2).w (by omega) (by omega)
    have hrec := ih
      { wx := acc.wx + (bbN : Int) * (ffpCtrlAt pt.ctrl ij.1 ij.2).wx
        wy := acc.wy + (bbN : Int) * (ffpCtrlAt pt.ctrl ij.1 ij.2).wy
        wz := acc.wz + (bbN : Int) * (ffpCtrlAt pt.ctrl ij.1 ij.2).wz
        w  := acc.w  + (bbN : Int) * (ffpCtrlAt pt.ctrl ij.1 ij.2).w }
      (fun x hx' => hMem x (by simp [hx']))
    dsimp only [List.foldl_cons, bbN] at hrec hx hy hz hw ⊢
    rw [Nat.zero_add, ffp_foldl_nat_shift rest _ _, Int.natCast_add, Int.add_mul]
    rcases hrec with ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem ffp_evalPatchPt_inI64 {pt : FfpPatch} {pu qu pv qv : Nat}
    (hp : FfpPatchValid pt) (hpu : pu ≤ qu) (hqu : qu ≤ ffpEvalDenMax)
    (hpv : pv ≤ qv) (hqv : qv ≤ ffpEvalDenMax) :
    FfpRatPt3InI64 (ffpEvalPatchPt pt pu qu pv qv) := by
  have hAll : ∀ ij ∈ ffpActivePairs pt.degU pt.degV, ij.1 ≤ pt.degU ∧ ij.2 ≤ pt.degV := by
    intro ij hij; unfold ffpActivePairs at hij
    rcases List.mem_flatMap.mp hij with ⟨i, hi, hij'⟩
    rcases List.mem_map.mp hij' with ⟨j, hj, rfl⟩
    exact ⟨by have := List.mem_range.mp hi; omega, by have := List.mem_range.mp hj; omega⟩
  have hSumLe : (ffpActivePairs pt.degU pt.degV).foldl (fun s ij =>
      s + ffpBernsteinScaled pt.degU ij.1 pu qu * ffpBernsteinScaled pt.degV ij.2 pv qv) 0 ≤
      32 ^ 3 * 32 ^ 3 := by
    have hRow : ∀ (i : Nat) (l : List Nat),
        (l.map fun j => (i, j)).foldl (fun s ij =>
          s + ffpBernsteinScaled pt.degU ij.1 pu qu * ffpBernsteinScaled pt.degV ij.2 pv qv) 0 =
        ffpBernsteinScaled pt.degU i pu qu *
          l.foldl (fun s j => s + ffpBernsteinScaled pt.degV j pv qv) 0 := fun i l => by
      induction l with
      | nil => simp
      | cons j rest ih =>
        simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
        rw [ffp_foldl_nat_shift (rest.map fun j => (i, j)) _ _, ih,
          ffp_foldl_nat_shift rest (fun j => ffpBernsteinScaled pt.degV j pv qv)
            (ffpBernsteinScaled pt.degV j pv qv), Nat.mul_add]
    have hOuter : ∀ (ls : List Nat),
        (ls.flatMap fun i => (List.range (pt.degV + 1)).map fun j => (i, j)).foldl (fun s ij =>
          s + ffpBernsteinScaled pt.degU ij.1 pu qu * ffpBernsteinScaled pt.degV ij.2 pv qv) 0 =
        ls.foldl (fun s i => s + ffpBernsteinScaled pt.degU i pu qu) 0 *
          (List.range (pt.degV + 1)).foldl (fun s j => s + ffpBernsteinScaled pt.degV j pv qv) 0
            := fun ls => by
      induction ls with
      | nil => simp
      | cons i rest ih =>
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, Nat.zero_add]
        rw [ffp_foldl_nat_shift (rest.flatMap _) _ _, hRow, ih,
          ffp_foldl_nat_shift rest (fun i => ffpBernsteinScaled pt.degU i pu qu)
            (ffpBernsteinScaled pt.degU i pu qu), Nat.add_mul]
    unfold ffpActivePairs; rw [hOuter]
    exact Nat.mul_le_mul
      (ffp_bernsteinScaled_sum_le hp.1 hp.2.1 hpu hqu)
      (ffp_bernsteinScaled_sum_le hp.2.2.1 hp.2.2.2.1 hpv hqv)
  have hb := ffp_evalPatchPt_foldl_bnd pt pu qu pv qv hp
    (ffpActivePairs pt.degU pt.degV) { wx := 0, wy := 0, wz := 0, w := 0 } hAll
  dsimp only at hb
  have hS : (((ffpActivePairs pt.degU pt.degV).foldl (fun s ij =>
      s + ffpBernsteinScaled pt.degU ij.1 pu qu *
        ffpBernsteinScaled pt.degV ij.2 pv qv) 0 : Nat) : Int) *
      (2 ^ 30 : Int) ≤ (1073741824 : Int) * (2 ^ 30 : Int) := by
    have h1 : (ffpActivePairs pt.degU pt.degV).foldl (fun s ij =>
        s + ffpBernsteinScaled pt.degU ij.1 pu qu * ffpBernsteinScaled pt.degV ij.2 pv qv) 0 ≤
        1073741824 := by omega
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h1) (by omega)
  unfold ffpEvalPatchPt FfpRatPt3InI64 ffpInI64
  dsimp only
  rcases hb with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- 14. [EXPORT 4] WP proof for `brep_ffp_eval_bezier_surf_box`. -/
private theorem ffp_eval_chkPC {c : Int} (hcI : ffpInI64 c) :
    (((BitVec.ofInt 64 c + 1073741824).toNat > (2147483648 : BitVec 64).toNat) →
      ¬ ffpInBound c ffpPatchCoordBound) ∧
    (¬ ((2147483648 : BitVec 64).toNat < (BitVec.ofInt 64 c + 1073741824).toNat) →
      ffpInBound c ffpPatchCoordBound) := by
  have hS : (2147483648 : BitVec 64) = BitVec.ofNat 64 (2 * 1073741824) := rfl
  have hB : (1073741824 : BitVec 64) = BitVec.ofNat 64 1073741824 := rfl
  exact ⟨fun hgt => by rw [BitVec.toNat_add, hB, hS] at hgt
                       exact ffp_bv64_range_fail hcI (by decide) rfl hgt,
         fun hle => by rw [BitVec.toNat_add, hB, hS] at hle
                       exact ffp_bv64_range_ok hcI (by decide) rfl hle⟩

private theorem ffp_eval_chkPW {w : Int} (hwI : ffpInI64 w) :
    (((BitVec.ofInt 64 w - 1).toNat ≥ (1048576 : BitVec 64).toNat) →
      ¬ ffpInPosBound w ffpPatchWeightMax) ∧
    (¬ ((1048576 : BitVec 64).toNat ≤ (BitVec.ofInt 64 w - 1).toNat) →
      ffpInPosBound w ffpPatchWeightMax) := by
  have hB : (1048576 : BitVec 64).toNat = 1048576 := rfl
  have h1 : (1 : BitVec 64) = 1#64 := rfl
  refine ⟨fun hge hOk => ?_, fun hlt => ?_⟩
  · have hOk' : ffpInPosBound w ((1048576 : Nat) : Int) := hOk
    have := (ffp_bv64_pos_bound_iff hwI (by decide) (by decide)).mpr hOk'
    rw [hB, h1] at hge; omega
  rw [hB, h1] at hlt
  exact (ffp_bv64_pos_bound_iff (B := 1048576) hwI (by decide) (by decide)).mp (by omega)

private theorem ffp_eval_box_scale_pad (pt : FfpPatch) :
    (ffpComputePatchAabb pt).scaleDen = 1 ∧ (ffpComputePatchAabb pt).pad = 0 := by
  unfold ffpComputePatchAabb
  cases h : ffpActiveCtrls pt with
  | nil => exact ⟨rfl, rfl⟩
  | cons q0 rest =>
    have hAux : ∀ (rs : List FfpRatPt3) (acc : FfpBox3), acc.scaleDen = 1 → acc.pad = 0 →
        (ffpBoxOfCtrlsAux rs acc).scaleDen = 1 ∧ (ffpBoxOfCtrlsAux rs acc).pad = 0 := fun rs => by
      induction rs with
      | nil => intro _ hs hp; exact ⟨hs, hp⟩
      | cons _ tl ih => intro _ _ _; exact ih _ rfl rfl
    exact hAux rest _ rfl rfl

private theorem ffp_eval_activeCtrls_valid {pt : FfpPatch} (hPtVal : FfpPatchValid pt) :
    ∀ p ∈ ffpActiveCtrls pt, FfpPatchPtValid p := by
  intro p hp; rcases List.mem_map.mp hp with ⟨⟨i', j'⟩, hmem, rfl⟩
  unfold ffpActivePairs at hmem
  rcases List.mem_flatMap.mp hmem with ⟨i0, hi0, h1'⟩
  rcases List.mem_map.mp h1' with ⟨j0, hj0, heq⟩
  injection heq with hiEq' hjEq'; subst hiEq' hjEq'
  exact hPtVal.2.2.2.2.2.2.2 i0 j0
    (by have := List.mem_range.mp hi0; omega) (by have := List.mem_range.mp hj0; omega)

local macro "ffp_ev_div" hDiv:term "," hToInt:term "," hOk:term "," hC60:term ","
    hwToNat:term "," hdPos:term "," hdHi:term : tactic =>
  `(tactic| (
    apply ffp_wp_call2_vv $hDiv
    refine ⟨by rw [$hToInt:term]; exact ($hC60 _ $hOk).1,
      by rw [$hToInt:term]; exact ($hC60 _ $hOk).2,
      by rw [$hwToNat:term]; exact $hdPos, by rw [$hwToNat:term]; exact $hdHi, ?_⟩
    rw [$hToInt:term, $hwToNat:term]))

private theorem ffp_wp_eval_le_chk {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hLe : Γ.Has "brep_ffp_le_mul_iu" brepFfpLeMulIuSpec)
    {a c d1 d2 : Int} {body : Expr Val Cont [i64]}
    (ha : ffpInBound a ffpPatchCoordBound) (hc : ffpInBound c ffpPatchCoordBound)
    (haI : ffpInI64 a) (hcI : ffpInI64 c)
    (hd1 : ffpInPosBound d1 ffpPatchWeightMax) (hd2 : ffpInPosBound d2 ffpPatchWeightMax)
    (hFail : ¬ a * d1 ≤ c * d2 → Q (6#64, ()) m)
    (hOk : a * d1 ≤ c * d2 → wp Γ Q X body m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_ffp_le_mul_iu"
         (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 d1),
          Arg.var (BitVec.ofInt 64 c), Arg.var (BitVec.ofInt 64 d2), ()) fun pr =>
       Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          (Arg.var pr.1, Arg.imm 0, ())⟩ fun peq =>
       Expr.jnz (Arg.var peq.1) (Expr.ret (Arg.imm 6, ())) body) m := by
  have hGtMin : ∀ v : Int, ffpInBound v ffpPatchCoordBound → -(2 ^ 63 : Int) < v := fun v hv => by
    unfold ffpInBound ffpPatchCoordBound at hv; omega
  have hd1N : (BitVec.ofInt 64 d1).toNat = d1.toNat :=
    ffp_bv64_ofInt_toNat_nonneg (by have := hd1.1; omega)
      (by have := hd1.2; unfold ffpPatchWeightMax at *; omega)
  have hd2N : (BitVec.ofInt 64 d2).toNat = d2.toNat :=
    ffp_bv64_ofInt_toNat_nonneg (by have := hd2.1; omega)
      (by have := hd2.2; unfold ffpPatchWeightMax at *; omega)
  have hd1C : (d1.toNat : Int) = d1 := Int.toNat_of_nonneg (by have := hd1.1; omega)
  have hd2C : (d2.toNat : Int) = d2 := Int.toNat_of_nonneg (by have := hd2.1; omega)
  apply ffp_wp_call4_vvvv hLe
  refine ⟨by rw [ffp_bv64_ofInt_toInt haI]; exact hGtMin a ha,
    by rw [ffp_bv64_ofInt_toInt hcI]; exact hGtMin c hc,
    by rw [hd1N]; have := hd1.1; omega, by rw [hd2N]; have := hd2.1; omega, ?_⟩
  rw [ffp_bv64_ofInt_toInt haI, ffp_bv64_ofInt_toInt hcI, hd1N, hd2N, hd1C, hd2C]
  apply ffp_wp_jnz_eq
  · intro hBad; dsimp only [Arg.val] at hBad
    exact hFail (fun hle => by rw [ite_eq_left hle] at hBad; exact absurd hBad (by decide))
  intro hOk'; dsimp only [Arg.val] at hOk'
  exact hOk (Classical.byContradiction fun hnot => by
    rw [ite_eq_right hnot] at hOk'; exact hOk' rfl)

private theorem ffp_wp_eval_store_out {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {outPtr : BitVec 64} {outM : FfpEvalOutModel} {R : Mem 64 → Prop}
    (hPtI : FfpRatPt3InI64 outM.pt) (hBoxI : FfpBox3InI64 outM.computedAabb)
    (hSc1 : outM.computedAabb.scaleDen = 1) (hPd0 : outM.computedAabb.pad = 0)
    (hMem : (FfpEvalOutSlot outPtr ⋆ R) m)
    (hDone : ∀ m12, (FfpEvalOutAt outPtr outM ⋆ R) m12 → Q (1#64, ()) m12) :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.pt.wx)) (Arg.var outPtr)
       (Expr.let_ ⟨OpCode.add i64,
           (Arg.var outPtr, Arg.imm 8, ())⟩ fun p1 =>
        Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.pt.wy)) (Arg.var p1.1)
        (Expr.let_ ⟨OpCode.add i64,
            (Arg.var outPtr, Arg.imm 16, ())⟩ fun p2 =>
         Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.pt.wz)) (Arg.var p2.1)
         (Expr.let_ ⟨OpCode.add i64,
             (Arg.var outPtr, Arg.imm 24, ())⟩ fun p3 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.pt.w)) (Arg.var p3.1)
          (Expr.let_ ⟨OpCode.add i64,
              (Arg.var outPtr, Arg.imm 32, ())⟩ fun p4 =>
           Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.computedAabb.xmin)) (Arg.var p4.1)
           (Expr.let_ ⟨OpCode.add i64,
               (Arg.var outPtr, Arg.imm 40, ())⟩ fun p5 =>
            Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.computedAabb.xmax)) (Arg.var p5.1)
            (Expr.let_ ⟨OpCode.add i64,
                (Arg.var outPtr, Arg.imm 48, ())⟩ fun p6 =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.computedAabb.ymin)) (Arg.var p6.1)
             (Expr.let_ ⟨OpCode.add i64,
                 (Arg.var outPtr, Arg.imm 56, ())⟩ fun p7 =>
              Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.computedAabb.ymax))
                (Arg.var p7.1)
              (Expr.let_ ⟨OpCode.add i64,
                  (Arg.var outPtr, Arg.imm 64, ())⟩ fun p8 =>
               Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.computedAabb.zmin))
                 (Arg.var p8.1)
               (Expr.let_ ⟨OpCode.add i64,
                   (Arg.var outPtr, Arg.imm 72, ())⟩ fun p9 =>
                Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outM.computedAabb.zmax))
                  (Arg.var p9.1)
                (Expr.let_ ⟨OpCode.add i64,
                    (Arg.var outPtr, Arg.imm 80, ())⟩ fun p10 =>
                 Expr.store (t := i64) (Arg.imm 1) (Arg.var p10.1)
                 (Expr.let_ ⟨OpCode.add i64,
                     (Arg.var outPtr, Arg.imm 88, ())⟩ fun p11 =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var p11.1)
                    (Expr.ret (Arg.imm 1, ())))))))))))))) m := by
  apply ffp_evalOutSlot_store_cont outM hPtI hBoxI hMem
  intro ok0 ok1 ok2 ok3 m4 hm4Eq ok4 ok5 ok6 ok7 ok8 ok9 ok10 ok11 m12 hm12Eq hm12
  have hOutB : ∀ k : Nat, outPtr + BitVec.ofNat 64 (32 + k) =
      outPtr + 32#64 + BitVec.ofNat 64 k := fun k => by
    rw [BitVec.add_assoc outPtr, show (32#64 : BitVec 64) =
      BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
  apply ffp_wp_store64_at rfl rfl ok0
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl rfl ok1
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl rfl ok2
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl rfl ok3
  rw [← hm4Eq]
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl rfl ok4
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl (hOutB 8) ok5
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl (hOutB 16) ok6
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl (hOutB 24) ok7
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl (hOutB 32) ok8
  apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl (hOutB 40) ok9
  apply ffp_wp_add_vi
  apply ffp_wp_store64_imm_at (show (1 : BitVec 64) =
    BitVec.ofInt 64 outM.computedAabb.scaleDen by rw [hSc1]; rfl) (hOutB 48) ok10
  apply ffp_wp_add_vi
  apply ffp_wp_store64_imm_at (show (0 : BitVec 64) =
    BitVec.ofInt 64 outM.computedAabb.pad by rw [hPd0]; rfl) (hOutB 56) ok11
  rw [← hm12Eq]; exact hDone m12 hm12

local macro "ffp_ev_box_chk" _hChk:term "," hI:term "," hFail6:term ","
    hP:term "," ok:ident : tactic =>
  `(tactic| (
    apply ffp_wp_add_vi; apply ffp_wp_jnz_ugt
    · intro hBad; exact $hFail6 (fun hv => (ffp_eval_chkPC $hI).1 hBad ($hP hv))
    intro hOk'; have $ok := (ffp_eval_chkPC $hI).2 hOk'))

local macro "ffp_ev_box_order" hI1:term "," hI2:term "," hFail6:term ","
    hP:term "," ok:ident : tactic =>
  `(tactic| (
    apply ffp_wp_jnz_sgt
    · intro hBad; have hgt := (ffp_bv64_ofInt_slt_true_iff $hI2 $hI1).mp hBad
      exact $hFail6 (fun hv => by have := $hP hv; omega)
    intro hle'; have $ok := (ffp_bv64_ofInt_slt_false_iff $hI2 $hI1).mp hle'))

public theorem brep_ffp_eval_bezier_surf_box_wp (Γ : Env)
    (hLe : Γ.Has "brep_ffp_le_mul_iu" brepFfpLeMulIuSpec)
    (hFloor : Γ.Has "brep_ffp_floor_div" brepFfpFloorDivSpec)
    (hCeil : Γ.Has "brep_ffp_ceil_div" brepFfpCeilDivSpec)
    (hBern : Γ.Has "brep_ffp_bernstein_scaled" brepFfpBernsteinScaledSpec) :
    ∀ xs m Q X, brepFfpEvalBezierSurfBoxSpec xs m Q X →
      Func.wp Γ brep_ffp_eval_bezier_surf_box.body xs m Q X := by
  dsimp only [brep_ffp_eval_bezier_surf_box]
  rintro ⟨pPtr, inpPtr, outPtr, ⟨⟩⟩ m Q X ⟨pt, inp, R, hm, hRoR, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hPtRo := ffp_patchRoAt_frame hm (fun mR hr => (hRoR mR hr).1)
  have hInRo := ffp_evalInRoAt_frame hm (fun mR hr => (hRoR mR hr).2)
  have hMem : FfpHoldQ ((FfpEvalOutSlot outPtr ⋆ R) m) := ⟨hm⟩
  rcases hPtRo with ⟨hdu64, hdv64, hKuLen, hKvLen, hCtrlLen, ldu, ldv,
    ⟨hbI, lbxmin, lbxmax, lbymin, lbymax, lbzmin, lbzmax, lbs, _⟩, hCtrlRo⟩
  rcases hInRo with ⟨hpu64, hqu64, hpv64, hqv64, hchk64, _, lpu, lqu, lpv, lqv, lchk, _⟩
  have hFail6 : ¬ FfpEvalOk pt inp → Q (6#64, ()) m := fun hNot =>
    hQ.val 6#64 m (Or.inr rfl) (ffp_fail6_iff hNot)
      (fun h => absurd h (by decide)) (fun _ => hMem.val)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h3N : (3 : BitVec 64).toNat = 3 := rfl
  have h32N : (32 : BitVec 64).toNat = 32 := rfl
  apply ffp_wp_load64 ldu
  apply ffp_wp_add_vi; apply ffp_wp_load64 ldv
  apply ffp_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hdu64, h1N] at h
    exact hFail6 (fun hv => by have := hv.1.1; omega)
  intro hdu1'; dsimp only [Arg.val] at hdu1'; rw [ffp_bv64_ofNat_toNat hdu64, h1N] at hdu1'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hdu64, h3N] at h
    exact hFail6 (fun hv => by have := hv.1.2.1; omega)
  intro hdu3'; dsimp only [Arg.val] at hdu3'; rw [ffp_bv64_ofNat_toNat hdu64, h3N] at hdu3'
  apply ffp_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hdv64, h1N] at h
    exact hFail6 (fun hv => by have := hv.1.2.2.1; omega)
  intro hdv1'; dsimp only [Arg.val] at hdv1'; rw [ffp_bv64_ofNat_toNat hdv64, h1N] at hdv1'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hdv64, h3N] at h
    exact hFail6 (fun hv => by have := hv.1.2.2.2.1; omega)
  intro hdv3'; dsimp only [Arg.val] at hdv3'; rw [ffp_bv64_ofNat_toNat hdv64, h3N] at hdv3'
  have hduLo : 1 ≤ pt.degU := by omega
  have hduHi : pt.degU ≤ 3 := by omega
  have hdvLo : 1 ≤ pt.degV := by omega
  have hdvHi : pt.degV ≤ 3 := by omega
  apply ffp_wp_load64 lpu
  apply ffp_wp_add_vi; apply ffp_wp_load64 lqu
  apply ffp_wp_add_vi; apply ffp_wp_load64 lpv
  apply ffp_wp_add_vi; apply ffp_wp_load64 lqv
  apply ffp_wp_add_vi; apply ffp_wp_load64 lchk
  apply ffp_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hqu64, h1N] at h
    exact hFail6 (fun hv => by have := hv.2.1; omega)
  intro hqu1'; dsimp only [Arg.val] at hqu1'; rw [ffp_bv64_ofNat_toNat hqu64, h1N] at hqu1'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hqu64, h32N] at h
    exact hFail6 (fun hv => by have := hv.2.2.1; unfold ffpEvalDenMax at this; omega)
  intro hqu32'; dsimp only [Arg.val] at hqu32'; rw [ffp_bv64_ofNat_toNat hqu64, h32N] at hqu32'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h
    rw [ffp_bv64_ofNat_toNat hpu64, ffp_bv64_ofNat_toNat hqu64] at h
    exact hFail6 (fun hv => by have := hv.2.2.2.1; omega)
  intro hpuLe'; dsimp only [Arg.val] at hpuLe'
  rw [ffp_bv64_ofNat_toNat hpu64, ffp_bv64_ofNat_toNat hqu64] at hpuLe'
  apply ffp_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hqv64, h1N] at h
    exact hFail6 (fun hv => by have := hv.2.2.2.2.1; omega)
  intro hqv1'; dsimp only [Arg.val] at hqv1'; rw [ffp_bv64_ofNat_toNat hqv64, h1N] at hqv1'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hqv64, h32N] at h
    exact hFail6 (fun hv => by have := hv.2.2.2.2.2.1; unfold ffpEvalDenMax at this; omega)
  intro hqv32'; dsimp only [Arg.val] at hqv32'; rw [ffp_bv64_ofNat_toNat hqv64, h32N] at hqv32'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h
    rw [ffp_bv64_ofNat_toNat hpv64, ffp_bv64_ofNat_toNat hqv64] at h
    exact hFail6 (fun hv => by have := hv.2.2.2.2.2.2.1; omega)
  intro hpvLe'; dsimp only [Arg.val] at hpvLe'
  rw [ffp_bv64_ofNat_toNat hpv64, ffp_bv64_ofNat_toNat hqv64] at hpvLe'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hchk64, h1N] at h
    exact hFail6 (fun hv => by have := hv.2.2.2.2.2.2.2.1; omega)
  intro hchkLe'; dsimp only [Arg.val] at hchkLe'; rw [ffp_bv64_ofNat_toNat hchk64, h1N] at hchkLe'
  have hquLo : 1 ≤ inp.qu := by omega
  have hquHi : inp.qu ≤ ffpEvalDenMax := by unfold ffpEvalDenMax; omega
  have hpuLe : inp.pu ≤ inp.qu := by omega
  have hqvLo : 1 ≤ inp.qv := by omega
  have hqvHi : inp.qv ≤ ffpEvalDenMax := by unfold ffpEvalDenMax; omega
  have hpvLe : inp.pv ≤ inp.qv := by omega
  have hchkLe : inp.checkAabb ≤ 1 := by omega
  -- Load patch->aabb fields
  have hAabbOff : ∀ k : Nat, pPtr + BitVec.ofNat 64 (64 + k) = pPtr + 64#64 + BitVec.ofNat 64 k
    := fun k => by
    rw [BitVec.add_assoc pPtr, show (64#64 : BitVec 64) =
      BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add]
  apply ffp_wp_add_vi; apply ffp_wp_load64 lbxmin
  apply ffp_wp_add_vi; apply ffp_wp_load64_at (hAabbOff 8) lbxmax
  apply ffp_wp_add_vi; apply ffp_wp_load64_at (hAabbOff 16) lbymin
  apply ffp_wp_add_vi; apply ffp_wp_load64_at (hAabbOff 24) lbymax
  apply ffp_wp_add_vi; apply ffp_wp_load64_at (hAabbOff 32) lbzmin
  apply ffp_wp_add_vi; apply ffp_wp_load64_at (hAabbOff 40) lbzmax
  apply ffp_wp_add_vi; apply ffp_wp_load64_at (hAabbOff 48) lbs
  -- Join for if (chk != 0) check box valid
  apply ffp_wp_join_id (ts := [])
    (P := fun () m' => m = m' ∧ (inp.checkAabb ≠ 0 → FfpBoxValid pt.aabb))
  · rintro ⟨⟩ m' ⟨rfl, hBoxOk⟩
    let BoxMatch (pts : List FfpRatPt3) (xminBv xmaxBv yminBv ymaxBv zminBv zmaxBv firstBv : BitVec
      64) : Prop :=
      match ffpBoxAcc pts with
      | none => firstBv = 1#64
      | some b => firstBv = 0#64 ∧
          xminBv = BitVec.ofInt 64 b.xmin ∧ xmaxBv = BitVec.ofInt 64 b.xmax ∧
          yminBv = BitVec.ofInt 64 b.ymin ∧ ymaxBv = BitVec.ofInt 64 b.ymax ∧
          zminBv = BitVec.ofInt 64 b.zmin ∧ zmaxBv = BitVec.ofInt 64 b.zmax
    let EvalMatch (pairs : List (Nat × Nat)) (hxBv hyBv hzBv hwBv : BitVec 64) : Prop :=
      let acc := ffpEvalAcc pt inp.pu inp.qu inp.pv inp.qv pairs
      hxBv = BitVec.ofInt 64 acc.wx ∧ hyBv = BitVec.ofInt 64 acc.wy ∧
      hzBv = BitVec.ofInt 64 acc.wz ∧ hwBv = BitVec.ofInt 64 acc.w
    let OuterInv : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64] → Mem 64 →
      Prop :=
      fun (hxBv, hyBv, hzBv, hwBv, x0, x1, y0, y1, z0, z1, f0, iBv, ()) m'' =>
        m = m'' ∧ iBv.toNat ≤ pt.degU + 1 ∧
        (∀ i' j', i' < iBv.toNat → j' ≤ pt.degV →
          FfpPatchPtValid (ffpCtrlAt pt.ctrl i' j') ∧
          (inp.checkAabb ≠ 0 → FfpPtInBox pt.aabb (ffpCtrlAt pt.ctrl i' j'))) ∧
        EvalMatch (ffpActivePairsUpTo pt.degV iBv.toNat 0) hxBv hyBv hzBv hwBv ∧
        BoxMatch ((ffpActivePairsUpTo pt.degV iBv.toNat 0).map fun ij => ffpCtrlAt pt.ctrl ij.1
          ij.2)
          x0 x1 y0 y1 z0 z1 f0
    let OuterRank : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64] → Nat :=
      fun (_, _, _, _, _, _, _, _, _, _, _, iBv, ()) => pt.degU + 1 - iBv.toNat
    apply ffp_wp_while_id OuterRank OuterInv
    · intro J hJ
      exact hJ _ m ⟨rfl, by simp, fun _ _ hi' => by simp at hi',
        ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    rintro Jout ⟨hxBv, hyBv, hzBv, hwBv, x0, x1, y0, y1, z0, z1, f0, iBv, ⟨⟩⟩ m''
      ⟨rfl, hiLe, hPrevI, hEvI, hBoxI⟩ hJout
    apply ffp_wp_jnz_ule
    · intro hiLeDu; dsimp only [Arg.val] at hiLeDu; rw [ffp_bv64_ofNat_toNat hdu64] at hiLeDu
      apply ffp_wp_call4_vvvv hBern
      refine ⟨by rw [ffp_bv64_ofNat_toNat hdu64]; exact hduLo,
        by rw [ffp_bv64_ofNat_toNat hdu64]; exact hduHi,
        by rw [ffp_bv64_ofNat_toNat hdu64]; exact hiLeDu,
        by rw [ffp_bv64_ofNat_toNat hpu64, ffp_bv64_ofNat_toNat hqu64]; exact hpuLe,
        by rw [ffp_bv64_ofNat_toNat hqu64]; exact hquHi, ?_⟩
      rw [ffp_bv64_ofNat_toNat hdu64, ffp_bv64_ofNat_toNat hpu64, ffp_bv64_ofNat_toNat hqu64]
      let InnerInv : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64] →
        Mem 64 → Prop :=
        fun (hx, hy, hz, hw, bx0, bx1, by0, by1, bz0, bz1, bf0, jBv, ()) mj =>
          m = mj ∧ jBv.toNat ≤ pt.degV + 1 ∧
          (∀ j', j' < jBv.toNat →
            FfpPatchPtValid (ffpCtrlAt pt.ctrl iBv.toNat j') ∧
            (inp.checkAabb ≠ 0 → FfpPtInBox pt.aabb (ffpCtrlAt pt.ctrl iBv.toNat j'))) ∧
          EvalMatch (ffpActivePairsUpTo pt.degV iBv.toNat jBv.toNat) hx hy hz hw ∧
          BoxMatch ((ffpActivePairsUpTo pt.degV iBv.toNat jBv.toNat).map fun ij => ffpCtrlAt pt.ctrl
            ij.1 ij.2)
            bx0 bx1 by0 by1 bz0 bz1 bf0
      let InnerRank : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64] → Nat :=
        fun (_, _, _, _, _, _, _, _, _, _, _, jBv, ()) => pt.degV + 1 - jBv.toNat
      apply ffp_wp_while_id InnerRank InnerInv
      · intro J hJ
        exact hJ _ m ⟨rfl, by simp, fun _ hj' => by simp at hj', hEvI, hBoxI⟩
      rintro Jin ⟨hx, hy, hz, hw, bx0, bx1, by0, by1, bz0, bz1, bf0, jBv, ⟨⟩⟩ mj
        ⟨rfl, hjLe, hPrevJ, hEvJ, hBoxJ⟩ hJin
      apply ffp_wp_jnz_ule
      · intro hjLeDv; dsimp only [Arg.val] at hjLeDv; rw [ffp_bv64_ofNat_toNat hdv64] at hjLeDv
        have hIdxLt : iBv.toNat * 4 + jBv.toNat < pt.ctrl.length := by omega
        let q := pt.ctrl[iBv.toNat * 4 + jBv.toNat]'hIdxLt
        have hqEq : ffpCtrlAt pt.ctrl iBv.toNat jBv.toNat = q := ffp_wp_getD_eq pt.ctrl hIdxLt
        rcases hCtrlRo.2 (iBv.toNat * 4 + jBv.toNat) hIdxLt with ⟨hqI, lwx, lwy, lwz, lw⟩
        have hCAddr : pPtr + 256 + (iBv * 4 + jBv) * 32 =
            pPtr + 256#64 + BitVec.ofNat 64 (32 * (iBv.toNat * 4 + jBv.toNat)) := by
          rw [show (256 : BitVec 64) = 256#64 from rfl]; congr 1; apply BitVec.eq_of_toNat_eq
          have h4 : (4 : BitVec 64).toNat = 4 := rfl
          rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, h4, h32N,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega
        have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c
          := fun _ _ _ h => congrArg (· + _) h
        apply ffp_wp_mul_vi; apply ffp_wp_add_vv
        apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv
        apply ffp_wp_load64_at hCAddr lwx
        apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
        apply ffp_wp_load64_at (hOff _ _ 8#64 hCAddr) lwy
        apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
        apply ffp_wp_load64_at (hOff _ _ 16#64 hCAddr) lwz
        apply ffp_wp_add_vi; apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
        apply ffp_wp_load64_at (hOff _ _ 24#64 hCAddr) lw
        apply ffp_wp_sub_vi; apply ffp_wp_jnz_uge
        · intro hBad
          exact hFail6 (fun hv => (ffp_eval_chkPW (w := q.w) hqI.2.2.2).1 hBad (by
            simpa only [hqEq] using (hv.1.2.2.2.2.2.2.2 _ _ hiLeDu hjLeDv).1))
        intro hWOk'
        have hWOk : ffpInPosBound q.w ffpPatchWeightMax :=
          (ffp_eval_chkPW (w := q.w) hqI.2.2.2).2 hWOk'
        ffp_ev_box_chk hFail6, (hqI.1 : ffpInI64 q.wx), hFail6, (fun hv => by
          simpa only [hqEq] using (hv.1.2.2.2.2.2.2.2 _ _ hiLeDu hjLeDv).2.1), hxOk
        ffp_ev_box_chk hFail6, (hqI.2.1 : ffpInI64 q.wy), hFail6, (fun hv => by
          simpa only [hqEq] using (hv.1.2.2.2.2.2.2.2 _ _ hiLeDu hjLeDv).2.2.1), hyOk
        ffp_ev_box_chk hFail6, (hqI.2.2.1 : ffpInI64 q.wz), hFail6, (fun hv => by
          simpa only [hqEq] using (hv.1.2.2.2.2.2.2.2 _ _ hiLeDu hjLeDv).2.2.2), hzOk
        have hqVal : FfpPatchPtValid q := ⟨hWOk, hxOk, hyOk, hzOk⟩
        have hwToNat : (BitVec.ofInt 64 q.w).toNat = q.w.toNat :=
          ffp_bv64_ofInt_toNat_nonneg (by have := hWOk.1; omega) (by
            have := hWOk.2; unfold ffpPatchWeightMax at *; omega)
        have hdPos : 1 ≤ q.w.toNat := by have := hWOk.1; omega
        have hdHi : q.w.toNat ≤ 2 ^ 30 := by have := hWOk.2; unfold ffpPatchWeightMax at *; omega
        apply ffp_wp_join_id (ts := [])
          (P := fun () m3 => m = m3 ∧ (inp.checkAabb ≠ 0 → FfpPtInBox pt.aabb q))
        · rintro ⟨⟩ m3 ⟨rfl, hPtInB⟩
          have hToIntX := ffp_bv64_ofInt_toInt hqI.1
          have hToIntY := ffp_bv64_ofInt_toInt hqI.2.1
          have hToIntZ := ffp_bv64_ofInt_toInt hqI.2.2.1
          have hC60 : ∀ v : Int, ffpInBound v ffpPatchCoordBound → -(2 ^ 60 : Int) ≤ v ∧ v ≤ 2 ^ 60
            := fun v hv => by
            unfold ffpInBound ffpPatchCoordBound at hv; omega
          ffp_ev_div hFloor, hToIntX, hxOk, hC60, hwToNat, hdPos, hdHi
          ffp_ev_div hCeil, hToIntX, hxOk, hC60, hwToNat, hdPos, hdHi
          ffp_ev_div hFloor, hToIntY, hyOk, hC60, hwToNat, hdPos, hdHi
          ffp_ev_div hCeil, hToIntY, hyOk, hC60, hwToNat, hdPos, hdHi
          ffp_ev_div hFloor, hToIntZ, hzOk, hC60, hwToNat, hdPos, hdHi
          ffp_ev_div hCeil, hToIntZ, hzOk, hC60, hwToNat, hdPos, hdHi
          let ptsNow := (ffpActivePairsUpTo pt.degV iBv.toNat jBv.toNat).map fun ij => ffpCtrlAt
            pt.ctrl ij.1 ij.2
          let ptsNext := (ffpActivePairsUpTo pt.degV iBv.toNat (jBv.toNat +
            1)).map fun ij => ffpCtrlAt pt.ctrl ij.1 ij.2
          have hPtsSnoc : ptsNext = ptsNow ++ [q] := by
            dsimp only [ptsNext, ptsNow]
            rw [ffpActivePairsUpTo_succ_j, List.map_append, List.map_singleton, hqEq]
          apply ffp_wp_join_id (ts := [i64, i64, i64, i64, i64, i64, i64])
            (P := fun (nx0, nx1, ny0, ny1, nz0, nz1, nf, ()) m4 =>
              m = m4 ∧ BoxMatch ptsNext nx0 nx1 ny0 ny1 nz0 nz1 nf)
          · rintro ⟨nx0, nx1, ny0, ny1, nz0, nz1, nf, ⟨⟩⟩ m4 ⟨rfl, hBoxNext⟩
            apply ffp_wp_call4_vvvv hBern
            refine ⟨by rw [ffp_bv64_ofNat_toNat hdv64]; exact hdvLo,
              by rw [ffp_bv64_ofNat_toNat hdv64]; exact hdvHi,
              by rw [ffp_bv64_ofNat_toNat hdv64]; exact hjLeDv,
              by rw [ffp_bv64_ofNat_toNat hpv64, ffp_bv64_ofNat_toNat hqv64]; exact hpvLe,
              by rw [ffp_bv64_ofNat_toNat hqv64]; exact hqvHi, ?_⟩
            rw [ffp_bv64_ofNat_toNat hdv64, ffp_bv64_ofNat_toNat hpv64, ffp_bv64_ofNat_toNat hqv64]
            apply ffp_wp_mul_vv
            apply ffp_wp_mul_vv; apply ffp_wp_add_vv
            apply ffp_wp_mul_vv; apply ffp_wp_add_vv
            apply ffp_wp_mul_vv; apply ffp_wp_add_vv
            apply ffp_wp_mul_vv; apply ffp_wp_add_vv
            apply ffp_wp_add_vi
            have hj1 : (jBv + 1).toNat = jBv.toNat + 1 := by
              rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
            have hbbEq : BitVec.ofNat 64 (ffpBernsteinScaled pt.degU iBv.toNat inp.pu inp.qu) *
                BitVec.ofNat 64 (ffpBernsteinScaled pt.degV jBv.toNat inp.pv inp.qv) =
                BitVec.ofInt 64 ((ffpBernsteinScaled pt.degU iBv.toNat inp.pu inp.qu *
                  ffpBernsteinScaled pt.degV jBv.toNat inp.pv inp.qv : Nat) : Int) := by
              rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq
              have hbu := ffp_bernsteinScaled_le hduLo hduHi hiLeDu hpuLe hquHi
              have hbv := ffp_bernsteinScaled_le hdvLo hdvHi hjLeDv hpvLe hqvHi
              have hbm := Nat.mul_le_mul hbu hbv
              rw [BitVec.toNat_mul, ffp_bv64_ofNat_toNat (by omega),
                ffp_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega),
                ffp_bv64_ofNat_toNat (by omega)]
            rcases hEvJ with ⟨rfl, rfl, rfl, rfl⟩
            refine hJin _ m (by dsimp only [InnerRank, vals, Arg.val]; omega)
              ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun j' hj' => ?_, ?_,
               by dsimp only [vals, Arg.val]; rw [hj1]; exact hBoxNext⟩
            · dsimp only [vals, Arg.val] at hj'
              by_cases hlt : j' < jBv.toNat
              · exact hPrevJ j' hlt
              have heq : j' = jBv.toNat := by omega
              subst heq; rw [hqEq]; exact ⟨hqVal, hPtInB⟩
            dsimp only [EvalMatch, vals, Arg.val]
            rw [hj1, ffpActivePairsUpTo_succ_j, ffpEvalAcc_snoc, hqEq, hbbEq]
            exact ⟨by rw [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add],
              by rw [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add],
              by rw [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add],
              by rw [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]⟩
          intro Jupd hJupd
          apply ffp_wp_jnz_ne
          · intro hfNe0; dsimp only [Arg.val] at hfNe0
            cases hAcc : ffpBoxAcc ptsNow with
            | none =>
              apply hJupd _ m; refine ⟨rfl, ?_⟩
              dsimp only [BoxMatch, vals, Arg.val]; rw [hPtsSnoc, ffpBoxAcc_snoc, hAcc]
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            | some b =>
              dsimp only [BoxMatch] at hBoxJ; rw [hAcc] at hBoxJ; exact absurd hBoxJ.1 hfNe0
          intro hfEq0; dsimp only [Arg.val] at hfEq0
          cases hAcc : ffpBoxAcc ptsNow with
          | none =>
            dsimp only [BoxMatch] at hBoxJ; rw [hAcc] at hBoxJ
            exact absurd (hBoxJ.symm.trans hfEq0) (by decide)
          | some b =>
            dsimp only [BoxMatch] at hBoxJ; rw [hAcc] at hBoxJ
            rcases hBoxJ with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hAllPrev : ∀ p ∈ ptsNow, FfpPatchPtValid p := by
              intro p hp; rcases List.mem_map.mp hp with ⟨⟨i', j'⟩, hmem, rfl⟩
              unfold ffpActivePairsUpTo at hmem
              rcases List.mem_append.mp hmem with h1 | h2
              · rcases List.mem_flatMap.mp h1 with ⟨i0, hi0, h1'⟩
                rcases List.mem_map.mp h1' with ⟨j0, hj0, heq⟩
                injection heq with hiEq hjEq; subst hiEq hjEq
                exact (hPrevI i0 j0 (List.mem_range.mp hi0) (by
                  have := List.mem_range.mp hj0; omega)).1
              rcases List.mem_map.mp h2 with ⟨j0, hj0, heq⟩
              injection heq with hiEq hjEq; subst hiEq hjEq
              exact (hPrevJ j0 (List.mem_range.mp hj0)).1
            have hbI' := ffp_boxAcc_inI64 hAllPrev hAcc
            have hxloI : ffpInI64 (ffpFloorDiv q.wx q.w.toNat) := by
              have := ffp_floorDiv_bnd (v := q.wx) hxOk hdPos; unfold ffpInI64; omega
            have hxhiI : ffpInI64 (ffpCeilDiv q.wx q.w.toNat) := by
              have := ffp_ceilDiv_bnd (v := q.wx) hxOk hdPos; unfold ffpInI64; omega
            have hyloI : ffpInI64 (ffpFloorDiv q.wy q.w.toNat) := by
              have := ffp_floorDiv_bnd (v := q.wy) hyOk hdPos; unfold ffpInI64; omega
            have hyhiI : ffpInI64 (ffpCeilDiv q.wy q.w.toNat) := by
              have := ffp_ceilDiv_bnd (v := q.wy) hyOk hdPos; unfold ffpInI64; omega
            have hzloI : ffpInI64 (ffpFloorDiv q.wz q.w.toNat) := by
              have := ffp_floorDiv_bnd (v := q.wz) hzOk hdPos; unfold ffpInI64; omega
            have hzhiI : ffpInI64 (ffpCeilDiv q.wz q.w.toNat) := by
              have := ffp_ceilDiv_bnd (v := q.wz) hzOk hdPos; unfold ffpInI64; omega
            apply ffp_wp_min_join hxloI hbI'.1; apply ffp_wp_max_join hxhiI hbI'.2.1
            apply ffp_wp_min_join hyloI hbI'.2.2.1; apply ffp_wp_max_join hyhiI hbI'.2.2.2.1
            apply ffp_wp_min_join hzloI hbI'.2.2.2.2.1; apply ffp_wp_max_join hzhiI hbI'.2.2.2.2.2.1
            apply hJupd _ m; refine ⟨rfl, ?_⟩
            dsimp only [BoxMatch, vals, Arg.val]; rw [hPtsSnoc, ffpBoxAcc_snoc, hAcc]
            exact ⟨hfEq0, rfl, rfl, rfl, rfl, rfl, rfl⟩
        intro Jchk hJchk
        apply ffp_wp_jnz_ne
        · intro hChkNe0'; dsimp only [Arg.val] at hChkNe0'
          have hChkNe0 : inp.checkAabb ≠ 0 := fun h0 => hChkNe0' (by rw [h0]; rfl)
          have hBV := hBoxOk hChkNe0
          apply ffp_wp_eval_le_chk hLe hBV.2.1 hxOk hbI.1 hqI.1 hWOk hBV.1
            (fun hNot => hFail6 (fun hv => hNot (by
              simpa only [hqEq] using ((hv.2.2.2.2.2.2.2.2 hChkNe0).2 _ _ hiLeDu hjLeDv).1)))
          intro h1Ok
          apply ffp_wp_eval_le_chk hLe hxOk hBV.2.2.1 hqI.1 hbI.2.1 hBV.1 hWOk
            (fun hNot => hFail6 (fun hv => hNot (by
              simpa only [hqEq] using ((hv.2.2.2.2.2.2.2.2 hChkNe0).2 _ _ hiLeDu hjLeDv).2.1)))
          intro h2Ok
          apply ffp_wp_eval_le_chk hLe hBV.2.2.2.1 hyOk hbI.2.2.1 hqI.2.1 hWOk hBV.1
            (fun hNot => hFail6 (fun hv => hNot (by
              simpa only [hqEq] using ((hv.2.2.2.2.2.2.2.2 hChkNe0).2 _ _ hiLeDu hjLeDv).2.2.1)))
          intro h3Ok
          apply ffp_wp_eval_le_chk hLe hyOk hBV.2.2.2.2.1 hqI.2.1 hbI.2.2.2.1 hBV.1 hWOk
            (fun hNot => hFail6 (fun hv => hNot (by
              simpa only [hqEq] using ((hv.2.2.2.2.2.2.2.2 hChkNe0).2 _ _ hiLeDu hjLeDv).2.2.2.1)))
          intro h4Ok
          apply ffp_wp_eval_le_chk hLe hBV.2.2.2.2.2.1 hzOk hbI.2.2.2.2.1 hqI.2.2.1 hWOk hBV.1
            (fun hNot => hFail6 (fun hv => hNot (by
              simpa only [hqEq] using ((hv.2.2.2.2.2.2.2.2 hChkNe0).2 _ _ hiLeDu
                hjLeDv).2.2.2.2.1)))
          intro h5Ok
          apply ffp_wp_eval_le_chk hLe hzOk hBV.2.2.2.2.2.2.1 hqI.2.2.1 hbI.2.2.2.2.2.1 hBV.1 hWOk
            (fun hNot => hFail6 (fun hv => hNot (by
              simpa only [hqEq] using ((hv.2.2.2.2.2.2.2.2 hChkNe0).2 _ _ hiLeDu
                hjLeDv).2.2.2.2.2)))
          intro h6Ok
          exact hJchk () m ⟨rfl, fun _ => ⟨h1Ok, h2Ok, h3Ok, h4Ok, h5Ok, h6Ok⟩⟩
        intro hChk0'; dsimp only [Arg.val] at hChk0'
        have hChk0 : inp.checkAabb = 0 := by
          have := congrArg BitVec.toNat hChk0'; rw [ffp_bv64_ofNat_toNat hchk64,
            h0N] at this; exact this
        exact hJchk () m ⟨rfl, fun h => absurd hChk0 h⟩
      intro hjDone; dsimp only [Arg.val] at hjDone; rw [ffp_bv64_ofNat_toNat hdv64] at hjDone
      have hjEq : jBv.toNat = pt.degV + 1 := by omega
      apply ffp_wp_add_vi
      have hi1 : (iBv + 1).toNat = iBv.toNat + 1 := by
        rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
      refine hJout _ m (by dsimp only [OuterRank, vals, Arg.val]; omega)
        ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun i' j' hi' hj' => ?_,
         by
           dsimp only [EvalMatch, vals, Arg.val]
           rw [hi1, ffpActivePairsUpTo_succ_i, ← hjEq]; exact hEvJ,
         by
           dsimp only [BoxMatch, vals, Arg.val]
           rw [hi1, ffpActivePairsUpTo_succ_i, ← hjEq]; exact hBoxJ⟩
      dsimp only [vals, Arg.val] at hi'
      by_cases hlt : i' < iBv.toNat
      · exact hPrevI i' j' hlt hj'
      have heq : i' = iBv.toNat := by omega
      subst heq; exact hPrevJ j' (by omega)
    intro hiDone; dsimp only [Arg.val] at hiDone; rw [ffp_bv64_ofNat_toNat hdu64] at hiDone
    have hiEq : iBv.toNat = pt.degU + 1 := by omega
    have hPtVal : FfpPatchValid pt :=
      ⟨hduLo, hduHi, hdvLo, hdvHi, hKuLen, hKvLen, hCtrlLen,
       fun i' j' hi' hj' => (hPrevI i' j' (by omega) hj').1⟩
    have hEvalOk : FfpEvalOk pt inp :=
      ⟨hPtVal, hquLo, hquHi, hpuLe, hqvLo, hqvHi, hpvLe, hchkLe,
       fun hne => ⟨hBoxOk hne, fun i' j' hi' hj' => (hPrevI i' j' (by omega) hj').2 hne⟩⟩
    let outM : FfpEvalOutModel :=
      { pt := ffpEvalPatchPt pt inp.pu inp.qu inp.pv inp.qv
        computedAabb := ffpComputePatchAabb pt }
    have hAccFull : ffpBoxAcc ((ffpActivePairsUpTo pt.degV iBv.toNat 0).map fun ij =>
        ffpCtrlAt pt.ctrl ij.1 ij.2) = some outM.computedAabb := by
      rw [hiEq, ffpActivePairsUpTo_full]; exact ffpBoxAcc_activeCtrls pt
    dsimp only [BoxMatch] at hBoxI; rw [hAccFull] at hBoxI
    rcases hBoxI with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [EvalMatch] at hEvI
    rw [hiEq, ffpActivePairsUpTo_full,
      show ffpEvalAcc pt inp.pu inp.qu inp.pv inp.qv (ffpActivePairs pt.degU pt.degV) =
        outM.pt from rfl] at hEvI
    rcases hEvI with ⟨rfl, rfl, rfl, rfl⟩
    have hPtOutI : FfpRatPt3InI64 outM.pt :=
      ffp_evalPatchPt_inI64 hPtVal hpuLe hquHi hpvLe hqvHi
    have hBoxOutI : FfpBox3InI64 outM.computedAabb :=
      ffp_boxAcc_inI64 (ffp_eval_activeCtrls_valid hPtVal) (ffpBoxAcc_activeCtrls pt)
    obtain ⟨hSc1, hPd0⟩ := ffp_eval_box_scale_pad pt
    exact ffp_wp_eval_store_out (outM := outM) hPtOutI hBoxOutI hSc1 hPd0 hMem.val (fun m12 hm12 =>
      hQ.val 1#64 m12 (Or.inl rfl) ⟨fun _ => hEvalOk, fun _ => rfl⟩
        (fun _ => hm12) (fun h => absurd rfl h))
  intro Jb hJb; apply ffp_wp_jnz_ne
  · intro hChkNe0'; dsimp only [Arg.val] at hChkNe0'
    have hChkNe0 : inp.checkAabb ≠ 0 := fun h0 => hChkNe0' (by rw [h0]; rfl)
    apply ffp_wp_sub_vi; apply ffp_wp_jnz_uge
    · intro hBad
      exact hFail6 (fun hv => (ffp_eval_chkPW hbI.2.2.2.2.2.2.1).1 hBad (hv.2.2.2.2.2.2.2.2
        hChkNe0).1.1)
    intro hbsOk'; have hbsOk := (ffp_eval_chkPW hbI.2.2.2.2.2.2.1).2 hbsOk'
    ffp_ev_box_chk hFail6, hbI.1, hFail6, (fun hv => (hv.2.2.2.2.2.2.2.2 hChkNe0).1.2.1), hb1
    ffp_ev_box_chk hFail6, hbI.2.1, hFail6, (fun hv => (hv.2.2.2.2.2.2.2.2 hChkNe0).1.2.2.1), hb2
    ffp_ev_box_chk hFail6, hbI.2.2.1, hFail6, (fun hv => (hv.2.2.2.2.2.2.2.2 hChkNe0).1.2.2.2.1),
      hb3
    ffp_ev_box_chk hFail6, hbI.2.2.2.1, hFail6,
      (fun hv => (hv.2.2.2.2.2.2.2.2 hChkNe0).1.2.2.2.2.1), hb4
    ffp_ev_box_chk hFail6, hbI.2.2.2.2.1, hFail6,
      (fun hv => (hv.2.2.2.2.2.2.2.2 hChkNe0).1.2.2.2.2.2.1), hb5
    ffp_ev_box_chk hFail6, hbI.2.2.2.2.2.1, hFail6,
      (fun hv => (hv.2.2.2.2.2.2.2.2 hChkNe0).1.2.2.2.2.2.2.1), hb6
    ffp_ev_box_order hbI.1, hbI.2.1, hFail6,
      (fun hv => (hv.2.2.2.2.2.2.2.2 hChkNe0).1.2.2.2.2.2.2.2.1), hxle
    ffp_ev_box_order hbI.2.2.1, hbI.2.2.2.1, hFail6,
      (fun hv => (hv.2.2.2.2.2.2.2.2 hChkNe0).1.2.2.2.2.2.2.2.2.1), hyle
    ffp_ev_box_order hbI.2.2.2.2.1, hbI.2.2.2.2.2.1, hFail6,
      (fun hv => (hv.2.2.2.2.2.2.2.2 hChkNe0).1.2.2.2.2.2.2.2.2.2), hzle
    exact hJb () m ⟨rfl, fun _ => ⟨hbsOk, hb1, hb2, hb3, hb4, hb5, hb6, hxle, hyle, hzle⟩⟩
  intro hChk0'; dsimp only [Arg.val] at hChk0'
  have hChk0 : inp.checkAabb = 0 := by
    have := congrArg BitVec.toNat hChk0'; rw [ffp_bv64_ofNat_toNat hchk64, h0N] at this; exact this
  exact hJb () m ⟨rfl, fun h => absurd hChk0 h⟩

#assert_std3 brep_ffp_eval_bezier_surf_box_wp

/-! ## 2. Export 3 (`brep_ffp_pipe_sweep_frames_wp`) -/

private theorem ffp_pipeStations_len_wp (frames : List FfpFrame) (profile : List FfpRatPt2) :
    (ffpPipeStations frames profile).length = frames.length * profile.length := by
  unfold ffpPipeStations
  induction frames with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem ffp_pipeStations_bnd_wp {frames : List FfpFrame} {profile : List FfpRatPt2}
    (hFr : ∀ fr ∈ frames, FfpFrameOk fr) (hPr : ∀ pr ∈ profile, FfpPipeProfPtValid pr) :
    ∀ q ∈ ffpPipeStations frames profile,
      1 ≤ q.w ∧ q.w ≤ 16384 ∧
      -(2 ^ 25 : Int) ≤ q.wx ∧ q.wx ≤ (2 ^ 25 : Int) ∧
      -(2 ^ 25 : Int) ≤ q.wy ∧ q.wy ≤ (2 ^ 25 : Int) ∧
      -(2 ^ 25 : Int) ≤ q.wz ∧ q.wz ≤ (2 ^ 25 : Int) := by
  intro q hq
  unfold ffpPipeStations at hq
  rcases List.mem_flatMap.mp hq with ⟨fr, hfrM, hqM⟩
  rcases List.mem_map.mp hqM with ⟨pr, hprM, rfl⟩
  have hF := hFr fr hfrM; have hP := hPr pr hprM
  rcases hF with ⟨⟨hs1, hs2⟩, ⟨hox1, hox2⟩, ⟨hoy1, hoy2⟩, ⟨hoz1, hoz2⟩,
    ⟨hux1, hux2⟩, ⟨huy1, huy2⟩, ⟨huz1, huz2⟩, ⟨hvx1, hvx2⟩, ⟨hvy1, hvy2⟩, ⟨hvz1, hvz2⟩, _⟩
  rcases hP with ⟨⟨hpw1, hpw2⟩, ⟨hpu1, hpu2⟩, ⟨hpv1, hpv2⟩⟩
  unfold ffpOriginBound ffpAxisBound ffpProfWeightMax ffpProfCoordBound at *
  have hMulB : ∀ (a b A B : Int), -A ≤ a → a ≤ A → -B ≤ b → b ≤ B → 0 ≤ A → 0 ≤ B →
      -(A * B) ≤ a * b ∧ a * b ≤ A * B := fun a b A B ha1 ha2 hb1 hb2 hA hB => by
    by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
    · have := Int.mul_le_mul ha2 hb2 hb0 hA; have := Int.mul_nonneg ha0 hb0
      have := Int.mul_nonneg hA hB; omega
    · have hnb : 0 ≤ -b := by omega
      have := Int.mul_le_mul ha2 (show -b ≤ B by omega) hnb hA
      have := Int.mul_nonneg ha0 hnb; have := Int.mul_nonneg hA hB; rw [Int.mul_neg] at *; omega
    · have hna : 0 ≤ -a := by omega
      have := Int.mul_le_mul (show -a ≤ A by omega) hb2 hb0 hA
      have := Int.mul_nonneg hna hb0; have := Int.mul_nonneg hA hB; rw [Int.neg_mul] at *; omega
    have hna : 0 ≤ -a := by omega
    have hnb : 0 ≤ -b := by omega
    have := Int.mul_le_mul (show -a ≤ A by omega) (show -b ≤ B by omega) hnb hA
    have := Int.mul_nonneg hna hnb; have := Int.mul_nonneg hA hB; rw [Int.neg_mul_neg] at *; omega
  have hw1 : 1 ≤ fr.s * pr.w := Int.mul_pos (by omega) (by omega)
  have hw2 : fr.s * pr.w ≤ 16384 := Int.mul_le_mul hs2 hpw2 (by omega) (by decide)
  have h1 := hMulB _ _ 16384 1024 (by omega) hw2 hox1 hox2 (by decide) (by decide)
  have h2 := hMulB _ _ 16384 1024 (by omega) hw2 hoy1 hoy2 (by decide) (by decide)
  have h3 := hMulB _ _ 16384 1024 (by omega) hw2 hoz1 hoz2 (by decide) (by decide)
  have hu1 := hMulB _ _ 16384 256 hpu1 hpu2 hux1 hux2 (by decide) (by decide)
  have hu2 := hMulB _ _ 16384 256 hpu1 hpu2 huy1 huy2 (by decide) (by decide)
  have hu3 := hMulB _ _ 16384 256 hpu1 hpu2 huz1 huz2 (by decide) (by decide)
  have hv1 := hMulB _ _ 16384 256 hpv1 hpv2 hvx1 hvx2 (by decide) (by decide)
  have hv2 := hMulB _ _ 16384 256 hpv1 hpv2 hvy1 hvy2 (by decide) (by decide)
  have hv3 := hMulB _ _ 16384 256 hpv1 hpv2 hvz1 hvz2 (by decide) (by decide)
  dsimp only [ffpPipeRingPt]
  exact ⟨hw1, hw2, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem ffp_pipe_foldback_iff {pu pv pw cn : Int} {cden : Nat}
    (hpu : ffpInBound pu ffpProfCoordBound) (hpv : ffpInBound pv ffpProfCoordBound)
    (hpw : ffpInPosBound pw ffpProfWeightMax) (hcn0 : 0 ≤ cn) (hcnM : cn ≤ ffpCurvMax)
    (hcd1 : 1 ≤ cden) (hcdM : cden ≤ ffpCurvMax) :
    let r2Bv := BitVec.ofInt 64 pu * BitVec.ofInt 64 pu + BitVec.ofInt 64 pv * BitVec.ofInt 64 pv
    let cn2Bv := BitVec.ofInt 64 cn * BitVec.ofInt 64 cn
    let pw2Bv := BitVec.ofInt 64 pw * BitVec.ofInt 64 pw
    let cd2Bv := BitVec.ofNat 64 cden * BitVec.ofNat 64 cden
    (r2Bv.toNat * cn2Bv.toNat < pw2Bv.toNat * cd2Bv.toNat) ↔
      (pu * pu + pv * pv) * (cn * cn) < (pw * pw) * ((cden : Int) * (cden : Int)) := by
  dsimp only
  unfold ffpInBound ffpInPosBound ffpProfCoordBound ffpProfWeightMax ffpCurvMax at *
  have hSq : ∀ (x B : Int), -B ≤ x → x ≤ B → 0 ≤ B → 0 ≤ x * x ∧ x * x ≤ B * B
    := fun x B hx1 hx2 hB => by
    by_cases h0 : 0 ≤ x
    · exact ⟨Int.mul_nonneg h0 h0, Int.mul_le_mul hx2 hx2 h0 hB⟩
    have hn : 0 ≤ -x := by omega
    have h1 := Int.mul_le_mul (show -x ≤ B by omega) (show -x ≤ B by omega) hn hB
    have h2 := Int.mul_nonneg hn hn; rw [Int.neg_mul_neg] at h1 h2; exact ⟨h2, h1⟩
  have hpu2 := hSq pu 16384 hpu.1 hpu.2 (by decide)
  have hpv2 := hSq pv 16384 hpv.1 hpv.2 (by decide)
  have hpw2 := hSq pw 64 (by omega) hpw.2 (by decide)
  have hcn2 := hSq cn 1048576 (by omega) hcnM (by decide)
  have hr2Eq : (BitVec.ofInt 64 pu * BitVec.ofInt 64 pu +
    BitVec.ofInt 64 pv * BitVec.ofInt 64 pv).toNat =
      (pu * pu + pv * pv).toNat := by
    rw [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]
    exact ffp_bv64_ofInt_toNat_nonneg (by omega) (by omega)
  have hcn2Eq : (BitVec.ofInt 64 cn * BitVec.ofInt 64 cn).toNat = (cn * cn).toNat := by
    rw [ffp_bv64_ofInt_mul]; exact ffp_bv64_ofInt_toNat_nonneg hcn2.1 (by omega)
  have hpw2Eq : (BitVec.ofInt 64 pw * BitVec.ofInt 64 pw).toNat = (pw * pw).toNat := by
    rw [ffp_bv64_ofInt_mul]; exact ffp_bv64_ofInt_toNat_nonneg hpw2.1 (by omega)
  have hcd2Eq : (BitVec.ofNat 64 cden * BitVec.ofNat 64 cden).toNat = cden * cden := by
    have hcd2Le : cden * cden ≤ 1048576 * 1048576 := Nat.mul_le_mul hcdM hcdM
    rw [BitVec.toNat_mul, ffp_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hr2Eq, hcn2Eq, hpw2Eq, hcd2Eq, ← Int.ofNat_lt, Int.natCast_mul, Int.natCast_mul,
    Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hcn2.1, Int.toNat_of_nonneg hpw2.1,
    Int.natCast_mul]

/-- 13. [EXPORT 3] WP proof for `brep_ffp_pipe_sweep_frames`. -/
private theorem ffp_pipe_chkPC {c : Int} (hcI : ffpInI64 c) :
    (((BitVec.ofInt 64 c + 16384).toNat > (32768 : BitVec 64).toNat) →
      ¬ ffpInBound c ffpProfCoordBound) ∧
    (¬ ((32768 : BitVec 64).toNat < (BitVec.ofInt 64 c + 16384).toNat) →
      ffpInBound c ffpProfCoordBound) := by
  have hS : (32768 : BitVec 64) = BitVec.ofNat 64 (2 * 16384) := rfl
  have hB : (16384 : BitVec 64) = BitVec.ofNat 64 16384 := rfl
  exact ⟨fun hgt => by rw [BitVec.toNat_add, hB, hS] at hgt
                       exact ffp_bv64_range_fail hcI (by decide) rfl hgt,
         fun hle => by rw [BitVec.toNat_add, hB, hS] at hle
                       exact ffp_bv64_range_ok hcI (by decide) rfl hle⟩

private theorem ffp_pipe_chkPW {w : Int} (hwI : ffpInI64 w) :
    (((BitVec.ofInt 64 w - 1).toNat ≥ (64 : BitVec 64).toNat) →
      ¬ ffpInPosBound w ffpProfWeightMax) ∧
    (¬ ((64 : BitVec 64).toNat ≤ (BitVec.ofInt 64 w - 1).toNat) →
      ffpInPosBound w ffpProfWeightMax) := by
  have h64 : (64 : BitVec 64).toNat = 64 := rfl
  have h1 : (1 : BitVec 64) = 1#64 := rfl
  refine ⟨fun hge hOk => ?_, fun hlt => ?_⟩
  · have hOk' : ffpInPosBound w ((64 : Nat) : Int) := hOk
    have := (ffp_bv64_pos_bound_iff hwI (by decide) (by decide)).mpr hOk'
    rw [h64, h1] at hge; omega
  rw [h64, h1] at hlt
  exact (ffp_bv64_pos_bound_iff (B := 64) hwI (by decide) (by decide)).mp (by omega)

private abbrev FfpPipeCubOk (frames : List FfpFrame) (mSt k : Nat) : Prop :=
  let km := if 0 < k then k - 1 else 0
  let kp2 := if k + 2 < mSt then k + 2 else mSt - 1
  1 ≤ 6 * (frames.getD k default).s + (frames.getD (k + 1) default).s -
      (frames.getD km default).s ∧
  1 ≤ 6 * (frames.getD (k + 1) default).s + (frames.getD k default).s -
      (frames.getD kp2 default).s

private abbrev ffpPipePatchWith (sts : List FfpRatPt3) (mSt nPts du mode k sIdx pid a : Nat) :
    FfpPatch :=
  let dv := if mode = ffpModeCubic then 3 else 1
  { degU := du, degV := dv, patchId := pid
    nKnotsU := 2 * (du + 1), nKnotsV := 2 * (dv + 1)
    seamFlags := ffpSpanSeamFlags mSt mode k, pad0 := 0, pad1 := 0
    aabb := { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0
              scaleDen := 1, pad := 0 }
    knotsU := ffpClampedKnots du, knotsV := ffpClampedKnots dv
    ctrl := ffpColCtrlPrefix sts mSt nPts du mode k sIdx a }

private theorem ffp_pipe_fail_merge {dstPtr outPtr : BitVec 64} {cap cnt0 pad0 : Nat}
    {sts : List FfpRatPt3} {mSt nPts du mode k sIdx pid a : Nat}
    {R : Mem 64 → Prop} {ma1 : Mem 64}
    (hpEq : pid = k * ffpLoopSegCount nPts du + sIdx) (hpLtCap : pid < cap)
    (hPpAddr : dstPtr + BitVec.ofNat 64 pid * 768 = dstPtr + BitVec.ofNat 64 (768 * pid))
    (hm : (FfpRatPt3ArrayAt (dstPtr + BitVec.ofNat 64 pid * 768 + 256#64)
        (ffpColCtrlPrefix sts mSt nPts du mode k sIdx a) ⋆
      (FfpPatchHdrAt (dstPtr + BitVec.ofNat 64 pid * 768) du
        (if mode = ffpModeCubic then 3 else 1) pid
        (2 * (du + 1)) (2 * ((if mode = ffpModeCubic then 3 else 1) + 1))
        (ffpSpanSeamFlags mSt mode k) 0 0 ⋆
       FfpBox3At (dstPtr + BitVec.ofNat 64 pid * 768 + 64#64)
        (ffpPipePatchWith sts mSt nPts du mode k sIdx pid a).aabb ⋆
       FfpKnotsAt (dstPtr + BitVec.ofNat 64 pid * 768 + 128#64) (ffpClampedKnots du) ⋆
       FfpKnotsAt (dstPtr + BitVec.ofNat 64 pid * 768 + 192#64)
        (ffpClampedKnots (if mode = ffpModeCubic then 3 else 1)) ⋆
       (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
        FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo sts mSt nPts du mode k sIdx) ⋆
        FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - pid - 1) ⋆ R))) ma1) :
    (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) ma1 := by
  let pt := ffpPipePatchWith sts mSt nPts du mode k sIdx pid a
  let RestF : Mem 64 → Prop :=
    FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
    FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo sts mSt nPts du mode k sIdx) ⋆
    FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - pid - 1) ⋆ R
  obtain ⟨mPtF, mRFF, huF, hdjF, hSubF, hRFF⟩ := sep_iff.mp (by
    fperm hm : ((FfpPatchHdrAt (dstPtr + BitVec.ofNat 64 pid * 768) du
      (if mode = ffpModeCubic then 3 else 1) pid (2 * (du + 1))
      (2 * ((if mode = ffpModeCubic then 3 else 1) + 1)) (ffpSpanSeamFlags mSt mode k) 0 0 ⋆
      FfpBox3At (dstPtr + BitVec.ofNat 64 pid * 768 + 64#64) pt.aabb ⋆
      FfpKnotsAt (dstPtr + BitVec.ofNat 64 pid * 768 + 128#64) (ffpClampedKnots du) ⋆
      FfpKnotsAt (dstPtr + BitVec.ofNat 64 pid * 768 + 192#64)
        (ffpClampedKnots (if mode = ffpModeCubic then 3 else 1)) ⋆
      FfpRatPt3ArrayAt (dstPtr + BitVec.ofNat 64 pid * 768 + 256#64) pt.ctrl) ⋆ RestF) ma1)
  have hSlotP : FfpPatchSlot (dstPtr + BitVec.ofNat 64 (768 * pid)) mPtF := by
    rw [← hPpAddr]
    have hCL : pt.ctrl.length = 16 := by simp [pt, ffpColCtrlPrefix]
    exact ffp_patchAt_to_slot ⟨hCL, hSubF⟩
  have hRecomb : (FfpPatchSlot (dstPtr + BitVec.ofNat 64 (768 * pid)) ⋆ RestF) ma1 :=
    sep_iff.mpr ⟨mPtF, mRFF, huF, hdjF, hSlotP, hRFF⟩
  dsimp only [RestF] at hRecomb
  have hPeelBack : (FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo sts mSt nPts du mode k sIdx) ⋆
      FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 *
        (ffpLoftPatchesUpTo sts mSt nPts du mode k sIdx).length))
        (cap - (ffpLoftPatchesUpTo sts mSt nPts du mode k sIdx).length) ⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ R)) ma1 := by
    rw [ffpLoftPatchesUpTo_len, ← hpEq, ffp_patchSlots_peel (by omega : 0 < cap - pid),
      ffp_patch_ptr_step dstPtr pid]
    fperm hRecomb
  have hMerged := ffp_patchArrayAt_merge_slots
    (by rw [ffpLoftPatchesUpTo_len]; omega) hPeelBack
  fperm hMerged

private theorem ffp_pipe_patch_valid_full {frames : List FfpFrame} {profile : List FfpRatPt2}
    {du mode k sIdx pid : Nat}
    (hduC : du = 1 ∨ du = 3) (hmodeOk : mode ≤ ffpModeCubic) (hmLo : 2 ≤ frames.length)
    (hkLt : k + 1 < frames.length) (hsLt : sIdx < ffpLoopSegCount profile.length du)
    (hAllFr : ∀ fr ∈ frames, FfpFrameOk fr) (hAllPr : ∀ pr ∈ profile, FfpPipeProfPtValid pr)
    (hCub : mode = ffpModeCubic → FfpPipeCubOk frames frames.length k) :
    FfpPatchValid (ffpPipePatchWith (ffpPipeStations frames profile) frames.length profile.length
      du mode k sIdx pid (du + 1)) := by
  let sts := ffpPipeStations frames profile
  have hStsLen : sts.length = frames.length *
    profile.length := ffp_pipeStations_len_wp frames profile
  have hStsBnd := ffp_pipeStations_bnd_wp hAllFr hAllPr
  unfold FfpPatchValid; dsimp only [ffpPipePatchWith]
  refine ⟨by rcases hduC with rfl | rfl <;> omega, by rcases hduC with rfl | rfl <;> omega,
    by split <;> omega, by split <;> omega,
    by simp [ffpClampedKnots], by simp [ffpClampedKnots],
    by simp [ffpColCtrlPrefix], fun a' j' ha' hj' => ?_⟩
  have hj3 : j' ≤ 3 := by
    have : (if mode = ffpModeCubic then 3 else 1) ≤ 3 := by split <;> omega
    omega
  change FfpPatchPtValid (ffpCtrlAt (ffpColCtrlPrefix sts frames.length profile.length du mode k
    sIdx (du + 1)) a' j')
  unfold ffpCtrlAt
  have hIdxLt : a' * 4 + j' < 16 := by rcases hduC with rfl | rfl <;> omega
  rw [ffp_wp_getD_eq _ (by simp [ffpColCtrlPrefix]; exact hIdxLt)]
  simp only [ffpColCtrlPrefix, List.getElem_map, List.getElem_range]
  have hdiv : (a' * 4 + j') / 4 = a' := by omega
  have hmod : (a' * 4 + j') % 4 = j' := by omega
  rw [hdiv, hmod, ite_eq_left (c := a' < du + 1 ∧ j' ≤ if mode = ffpModeCubic then 3 else 1)
    ⟨by omega, hj'⟩]
  let pi' := if sIdx * du + a' < profile.length then sIdx * du + a' else sIdx * du +
    a' - profile.length
  have hpiLt' : pi' < profile.length := by
    dsimp only [pi', ffpLoopSegCount] at hsLt ⊢
    rcases hduC with rfl | rfl <;> simp at hsLt <;> split <;> omega
  exact ffp_loft_col_entry_valid hStsBnd hStsLen hmLo hkLt hpiLt' hj'
    (by by_cases hm0 : mode = ffpModeRuled
        · exact Or.inl hm0
        have hm1 : mode = ffpModeCubic := by unfold ffpModeRuled ffpModeCubic at *; omega
        have hSW := hCub hm1
        have hpw1 : 1 ≤ (profile.getD pi' default).w := by
          rw [ffp_wp_getD_eq _ hpiLt']; exact (hAllPr _ (List.getElem_mem hpiLt')).1.1
        have hG0 := ffp_pipeStations_getD frames profile (show k < frames.length by omega) hpiLt'
        have hG1 := ffp_pipeStations_getD frames profile hkLt hpiLt'
        have hGm := ffp_pipeStations_getD frames profile
          (show (if 0 < k then k - 1 else 0) < frames.length by split <;> omega) hpiLt'
        have hG2 := ffp_pipeStations_getD frames profile
          (show (if k + 2 < frames.length then k +
            2 else frames.length - 1) < frames.length by split <;> omega) hpiLt'
        refine Or.inr ⟨?_, ?_⟩
        · dsimp only [sts]; rw [hG0, hG1, hGm]; dsimp only [ffpPipeRingPt]
          have hEq : 6 * ((frames.getD k default).s * (profile.getD pi' default).w) +
              (frames.getD (k + 1) default).s * (profile.getD pi' default).w -
              (frames.getD (if 0 < k then k - 1 else 0) default).s * (profile.getD pi' default).w =
              (6 * (frames.getD k default).s + (frames.getD (k + 1) default).s -
                (frames.getD (if 0 < k then k -
                  1 else 0) default).s) * (profile.getD pi' default).w := by grind
          rw [hEq]; exact Int.mul_pos hSW.1 hpw1
        dsimp only [sts]; rw [hG0, hG1, hG2]; dsimp only [ffpPipeRingPt]
        have hEq : 6 * ((frames.getD (k + 1) default).s * (profile.getD pi' default).w) +
            (frames.getD k default).s * (profile.getD pi' default).w -
            (frames.getD (if k + 2 < frames.length then k +
              2 else frames.length - 1) default).s * (profile.getD pi' default).w =
            (6 * (frames.getD (k + 1) default).s + (frames.getD k default).s -
              (frames.getD (if k + 2 < frames.length then k +
                2 else frames.length - 1) default).s) * (profile.getD pi' default).w := by grind
        rw [hEq]; exact Int.mul_pos hSW.2 hpw1)

private theorem ffp_pipe_snoc_step {dstPtr outPtr : BitVec 64} {cap cnt0 pad0 : Nat}
    {sts : List FfpRatPt3} {mSt nPts du mode k sIdx pid : Nat}
    {R : Mem 64 → Prop} {mA : Mem 64}
    (hpEq : pid = k * ffpLoopSegCount nPts du + sIdx) (_hpLtCap : pid < cap)
    (hmA : (FfpPatchAt (dstPtr + BitVec.ofNat 64 (768 * pid))
        (ffpLoftPatch sts mSt nPts du mode k sIdx) ⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
       FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo sts mSt nPts du mode k sIdx) ⋆
       FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - pid - 1) ⋆ R)) mA) :
    (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
     FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo sts mSt nPts du mode k (sIdx + 1)) ⋆
     FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - (pid + 1)) ⋆ R) mA := by
  rw [ffpLoftPatchesUpTo_succ_s]
  have hLenUp : (ffpLoftPatchesUpTo sts mSt nPts du mode k sIdx).length = pid := by
    rw [ffpLoftPatchesUpTo_len, hpEq]
  rw [show cap - pid - 1 = cap - (pid + 1) by omega] at hmA
  obtain ⟨mArr, mRem, huA, hdjA, hArr, hRem⟩ := sep_iff.mp (by
    fperm hmA : ((FfpPatchArrayAt dstPtr _ ⋆
      FfpPatchAt (dstPtr + BitVec.ofNat 64 (768 * pid)) _) ⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
       FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pid + 1))) (cap - (pid + 1)) ⋆ R)) mA)
  rw [← hLenUp] at hArr
  have hComb := sep_iff.mpr ⟨mArr, mRem, huA, hdjA, ffp_patchArrayAt_snoc hArr, hRem⟩
  fperm hComb

private theorem ffp_wp_pipe_loop1_body {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hFrame : Γ.Has "brep_ffp_check_frame" brepFfpCheckFrameSpec)
    {frames : List FfpFrame} {frPtr fkBv : BitVec 64} {Jf : Cont [i64]}
    (hFrRo : FfpFrameRoArrayAt frPtr frames m) (hmB : frames.length ≤ 64)
    (hfkLt : fkBv.toNat < frames.length)
    (hFail : ¬ (FfpFrameOk (frames[fkBv.toNat]'hfkLt) ∧
      0 ≤ (frames[fkBv.toNat]'hfkLt).curvNum ∧
      (frames[fkBv.toNat]'hfkLt).curvNum ≤ (ffpCurvMax : Int)) → Q (6#64, ()) m)
    (hNext : (FfpFrameOk (frames[fkBv.toNat]'hfkLt) ∧
      0 ≤ (frames[fkBv.toNat]'hfkLt).curvNum ∧
      (frames[fkBv.toNat]'hfkLt).curvNum ≤ (ffpCurvMax : Int)) →
      Jf (fkBv + 1, ()) m) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.mul i64,
          (Arg.var fkBv, Arg.imm 112, ())⟩ fun p0 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var frPtr, Arg.var p0.1, ())⟩ fun p1 =>
       Expr.call (as := [i64]) (bs := [i64]) "brep_ffp_check_frame" (Arg.var p1.1, ()) fun rc =>
       Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
          (Arg.var rc.1, Arg.imm 1, ())⟩ fun pne =>
       Expr.jnz (Arg.var pne.1) (Expr.ret (Arg.imm 6, ()))
         (Expr.let_ ⟨OpCode.mul i64,
             (Arg.var fkBv, Arg.imm 112, ())⟩ fun q0 =>
          Expr.let_ ⟨OpCode.add i64,
             (Arg.var frPtr, Arg.var q0.1, ())⟩ fun q1 =>
          Expr.let_ ⟨OpCode.add i64,
             (Arg.var q1.1, Arg.imm 104, ())⟩ fun q2 =>
          Expr.load i64 (Arg.var q2.1) fun cn1 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
             (Arg.var cn1, Arg.imm 0, ())⟩ fun plt =>
          Expr.jnz (Arg.var plt.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ ⟨OpCode.mul i64,
                (Arg.var fkBv, Arg.imm 112, ())⟩ fun r0 =>
             Expr.let_ ⟨OpCode.add i64,
                (Arg.var frPtr, Arg.var r0.1, ())⟩ fun r1 =>
             Expr.let_ ⟨OpCode.add i64,
                (Arg.var r1.1, Arg.imm 104, ())⟩ fun r2 =>
             Expr.load i64 (Arg.var r2.1) fun cn2 =>
             Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                (Arg.var cn2, Arg.imm 1048576, ())⟩ fun pgt =>
             Expr.jnz (Arg.var pgt.1) (Expr.ret (Arg.imm 6, ()))
               (Expr.let_ ⟨OpCode.add i64,
                   (Arg.var fkBv, Arg.imm 1, ())⟩ fun fk1 =>
                Expr.jump Jf (Arg.var fk1.1, ()))))) m := by
  let fr := frames[fkBv.toNat]'hfkLt
  have hCurvN : (1048576 : BitVec 64).toNat = 1048576 := rfl
  have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c := fun _ _ _ h => congrArg (· + _) h
  have hFrAddr : frPtr + fkBv * 112 = frPtr + BitVec.ofNat 64 (112 * fkBv.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h112 : (112 : BitVec 64).toNat = 112 := rfl
    rw [BitVec.toNat_mul, h112, Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_call1_v hFrame
  refine ⟨fr, by rw [hFrAddr]; exact hFrRo.2 fkBv.toNat hfkLt, fun rc hrc hrcIff => ?_⟩
  apply ffp_wp_jnz_ne
  · intro hNe1; dsimp only [Arg.val] at hNe1; exact hFail (fun h => hNe1 (hrcIff.mpr h.1))
  intro hEq1; dsimp only [Arg.val] at hEq1
  have hfrOk : FfpFrameOk fr := hrcIff.mp hEq1
  have hFrRec := hFrRo.2 fkBv.toNat hfkLt
  have hcnI : ffpInI64 fr.curvNum := hFrRec.1.2.2.2.2.2.2.2.2.2.2.2.2.2
  have lcn := hFrRec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 104#64 hFrAddr) lcn; apply ffp_wp_jnz_slt
  · intro hNeg; dsimp only [Arg.val] at hNeg
    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hNeg
    have hlt := (ffp_bv64_ofInt_slt_true_iff hcnI ⟨by decide, by decide⟩).mp hNeg
    exact hFail (fun h => by have := h.2.1; dsimp only [fr] at hlt; omega)
  intro hNonneg'; dsimp only [Arg.val] at hNonneg'
  rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at hNonneg'
  have hNonneg : 0 ≤ fr.curvNum :=
    (ffp_bv64_ofInt_slt_false_iff hcnI ⟨by decide, by decide⟩).mp hNonneg'
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 104#64 hFrAddr) lcn; apply ffp_wp_jnz_ugt
  · intro hBad; dsimp only [Arg.val] at hBad
    have hcnNat : (BitVec.ofInt 64 fr.curvNum).toNat = fr.curvNum.toNat :=
      ffp_bv64_ofInt_toNat_nonneg hNonneg (by unfold ffpInI64 at hcnI; omega)
    dsimp only [fr] at hcnNat hNonneg
    rw [hcnNat, hCurvN] at hBad
    exact hFail (fun h => by have := h.2.2; unfold ffpCurvMax at this; omega)
  intro hcnOk'; dsimp only [Arg.val] at hcnOk'
  have hcnNat : (BitVec.ofInt 64 fr.curvNum).toNat = fr.curvNum.toNat :=
    ffp_bv64_ofInt_toNat_nonneg hNonneg (by unfold ffpInI64 at hcnI; omega)
  rw [hcnNat, hCurvN] at hcnOk'
  have hcnLe : fr.curvNum ≤ (ffpCurvMax : Int) := by unfold ffpCurvMax; omega
  apply ffp_wp_add_vi; exact hNext ⟨hfrOk, hNonneg, hcnLe⟩

private theorem ffp_wp_pipe_loop2_body {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {profile : List FfpRatPt2} {prPtr piBv : BitVec 64} {Jp : Cont [i64]}
    (hPrRo : FfpRatPt2RoArrayAt prPtr profile m) (hnB : profile.length ≤ 192)
    (hpiLt : piBv.toNat < profile.length)
    (hFail : ¬ FfpPipeProfPtValid (profile[piBv.toNat]'hpiLt) → Q (6#64, ()) m)
    (hNext : FfpPipeProfPtValid (profile[piBv.toNat]'hpiLt) → Jp (piBv + 1, ()) m) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.mul i64,
          (Arg.var piBv, Arg.imm 32, ())⟩ fun p0 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var prPtr, Arg.var p0.1, ())⟩ fun p1 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var p1.1, Arg.imm 16, ())⟩ fun p2 =>
       Expr.load i64 (Arg.var p2.1) fun pw =>
       Expr.let_ ⟨OpCode.sub i64,
          (Arg.var pw, Arg.imm 1, ())⟩ fun pw1 =>
       Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
          (Arg.var pw1.1, Arg.imm 64, ())⟩ fun pge =>
       Expr.jnz (Arg.var pge.1) (Expr.ret (Arg.imm 6, ()))
         (Expr.let_ ⟨OpCode.mul i64,
             (Arg.var piBv, Arg.imm 32, ())⟩ fun q0 =>
          Expr.let_ ⟨OpCode.add i64,
             (Arg.var prPtr, Arg.var q0.1, ())⟩ fun q1 =>
          Expr.load i64 (Arg.var q1.1) fun pu =>
          Expr.let_ ⟨OpCode.add i64,
             (Arg.var pu, Arg.imm 16384, ())⟩ fun pu1 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
             (Arg.var pu1.1, Arg.imm 32768, ())⟩ fun pgt1 =>
          Expr.jnz (Arg.var pgt1.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ ⟨OpCode.mul i64,
                (Arg.var piBv, Arg.imm 32, ())⟩ fun r0 =>
             Expr.let_ ⟨OpCode.add i64,
                (Arg.var prPtr, Arg.var r0.1, ())⟩ fun r1 =>
             Expr.let_ ⟨OpCode.add i64,
                (Arg.var r1.1, Arg.imm 8, ())⟩ fun r2 =>
             Expr.load i64 (Arg.var r2.1) fun pv =>
             Expr.let_ ⟨OpCode.add i64,
                (Arg.var pv, Arg.imm 16384, ())⟩ fun pv1 =>
             Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                (Arg.var pv1.1, Arg.imm 32768, ())⟩ fun pgt2 =>
             Expr.jnz (Arg.var pgt2.1) (Expr.ret (Arg.imm 6, ()))
               (Expr.let_ ⟨OpCode.add i64,
                   (Arg.var piBv, Arg.imm 1, ())⟩ fun pi1 =>
                Expr.jump Jp (Arg.var pi1.1, ()))))) m := by
  let pr := profile[piBv.toNat]'hpiLt
  rcases hPrRo.2 piBv.toNat hpiLt with ⟨hprI, lwu, lwv, lw, _⟩
  have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c := fun _ _ _ h => congrArg (· + _) h
  have hPAddr : prPtr + piBv * 32 = prPtr + BitVec.ofNat 64 (32 * piBv.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h32 : (32 : BitVec 64).toNat = 32 := rfl
    rw [BitVec.toNat_mul, h32, Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 16#64 hPAddr) lw; apply ffp_wp_sub_vi; apply ffp_wp_jnz_uge
  · intro hBad; exact hFail (fun hv => (ffp_pipe_chkPW hprI.2.2.1).1 hBad hv.1)
  intro hwOk'; have hwOk := (ffp_pipe_chkPW hprI.2.2.1).2 hwOk'
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hPAddr lwu
  apply ffp_wp_add_vi; apply ffp_wp_jnz_ugt
  · intro hBad; exact hFail (fun hv => (ffp_pipe_chkPC hprI.1).1 hBad hv.2.1)
  intro hwuOk'; have hwuOk := (ffp_pipe_chkPC hprI.1).2 hwuOk'
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 8#64 hPAddr) lwv; apply ffp_wp_add_vi; apply ffp_wp_jnz_ugt
  · intro hBad; exact hFail (fun hv => (ffp_pipe_chkPC hprI.2.1).1 hBad hv.2.2)
  intro hwvOk'; have hwvOk := (ffp_pipe_chkPC hprI.2.1).2 hwvOk'
  apply ffp_wp_add_vi; exact hNext ⟨hwOk, hwuOk, hwvOk⟩

private theorem ffp_wp_pipe_loop3_body {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hCmp : Γ.Has "brep_ffp_cmp_mul_u64" brepFfpCmpMulU64Spec)
    {frames : List FfpFrame} {profile : List FfpRatPt2} {frPtr prPtr fkBv : BitVec 64}
    {curvDen : Nat} {Jfo : Cont [i64, i64]}
    (hFrRo : FfpFrameRoArrayAt frPtr frames m) (hPrRo : FfpRatPt2RoArrayAt prPtr profile m)
    (hmB : frames.length ≤ 64) (hnB : profile.length ≤ 192)
    (hcdLo : 1 ≤ curvDen) (hcdHi : curvDen ≤ ffpCurvMax)
    (hfkLt : fkBv.toNat < frames.length)
    (hFrV : 0 ≤ (frames[fkBv.toNat]'hfkLt).curvNum ∧
      (frames[fkBv.toNat]'hfkLt).curvNum ≤ (ffpCurvMax : Int))
    (hAllPr : ∀ pr ∈ profile, FfpPipeProfPtValid pr)
    (hFail : ∀ pr ∈ profile,
      ¬ ((pr.wu * pr.wu + pr.wv * pr.wv) *
        ((frames[fkBv.toNat]'hfkLt).curvNum * (frames[fkBv.toNat]'hfkLt).curvNum) <
        (pr.w * pr.w) * ((curvDen : Int) * (curvDen : Int))) → Q (7#64, ()) m)
    (hNext : (∀ pr ∈ profile,
      (pr.wu * pr.wu + pr.wv * pr.wv) *
        ((frames[fkBv.toNat]'hfkLt).curvNum * (frames[fkBv.toNat]'hfkLt).curvNum) <
        (pr.w * pr.w) * ((curvDen : Int) * (curvDen : Int))) →
      Jfo (fkBv + 1, BitVec.ofNat 64 profile.length, ()) m) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.mul i64,
          (Arg.var fkBv, Arg.imm 112, ())⟩ fun p0 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var frPtr, Arg.var p0.1, ())⟩ fun p1 =>
       Expr.let_ ⟨OpCode.add i64,
          (Arg.var p1.1, Arg.imm 104, ())⟩ fun p2 =>
       Expr.load i64 (Arg.var p2.1) fun cn =>
       Expr.let_ ⟨OpCode.mul i64,
          (Arg.var cn, Arg.var cn, ())⟩ fun cn2 =>
       Expr.group (sig := [[i64]]) (fun Jfi => Blocks.cons (fun piBv =>
         Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            (Arg.var piBv.1, Arg.var (BitVec.ofNat 64 profile.length), ())⟩ fun plt =>
         Expr.jnz (Arg.var plt.1)
           (Expr.let_ ⟨OpCode.mul i64,
               (Arg.var piBv.1, Arg.imm 32, ())⟩ fun q0 =>
            Expr.let_ ⟨OpCode.add i64,
               (Arg.var prPtr, Arg.var q0.1, ())⟩ fun q1 =>
            Expr.load i64 (Arg.var q1.1) fun pu =>
            Expr.let_ ⟨OpCode.mul i64,
               (Arg.var piBv.1, Arg.imm 32, ())⟩ fun r0 =>
            Expr.let_ ⟨OpCode.add i64,
               (Arg.var prPtr, Arg.var r0.1, ())⟩ fun r1 =>
            Expr.let_ ⟨OpCode.add i64,
               (Arg.var r1.1, Arg.imm 8, ())⟩ fun r2 =>
            Expr.load i64 (Arg.var r2.1) fun pv =>
            Expr.let_ ⟨OpCode.mul i64,
               (Arg.var piBv.1, Arg.imm 32, ())⟩ fun s0 =>
            Expr.let_ ⟨OpCode.add i64,
               (Arg.var prPtr, Arg.var s0.1, ())⟩ fun s1 =>
            Expr.let_ ⟨OpCode.add i64,
               (Arg.var s1.1, Arg.imm 16, ())⟩ fun s2 =>
            Expr.load i64 (Arg.var s2.1) fun pw =>
            Expr.let_ ⟨OpCode.mul i64,
               (Arg.var pu, Arg.var pu, ())⟩ fun pu2 =>
            Expr.let_ ⟨OpCode.mul i64,
               (Arg.var pv, Arg.var pv, ())⟩ fun pv2 =>
            Expr.let_ ⟨OpCode.add i64,
               (Arg.var pu2.1, Arg.var pv2.1, ())⟩ fun r2s =>
            Expr.let_ ⟨OpCode.mul i64,
               (Arg.var pw, Arg.var pw, ())⟩ fun pw2 =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_ffp_cmp_mul_u64"
              (Arg.var r2s.1, Arg.var cn2.1, Arg.var pw2.1,
               Arg.var (BitVec.ofNat 64 curvDen * BitVec.ofNat 64 curvDen), ()) fun cr =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               (Arg.var cr.1, Arg.imm 1, ())⟩ fun cne =>
            Expr.jnz (Arg.var cne.1) (Expr.ret (Arg.imm 7, ()))
              (Expr.let_ ⟨OpCode.add i64,
                  (Arg.var piBv.1, Arg.imm 1, ())⟩ fun pi1 =>
               Expr.jump Jfi.1 (Arg.var pi1.1, ())))
           (Expr.let_ ⟨OpCode.add i64,
               (Arg.var fkBv, Arg.imm 1, ())⟩ fun fk1 =>
            Expr.jump Jfo (Arg.var fk1.1, Arg.var piBv.1, ()))) Blocks.nil)
         fun Jfi => Expr.jump Jfi.1 (Arg.imm 0, ())) m := by
  let fr := frames[fkBv.toNat]'hfkLt
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have hn64 : profile.length < 2 ^ 64 := by omega
  have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c := fun _ _ _ h => congrArg (· + _) h
  have hFrAddr : frPtr + fkBv * 112 = frPtr + BitVec.ofNat 64 (112 * fkBv.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h112 : (112 : BitVec 64).toNat = 112 := rfl
    rw [BitVec.toNat_mul, h112, Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]; omega
  have lcn := (hFrRo.2 fkBv.toNat hfkLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
  apply ffp_wp_load64_at (hOff _ _ 104#64 hFrAddr) lcn; apply ffp_wp_mul_vv
  let FbInInv : Tup Val [i64] → Mem 64 → Prop := fun (piBv, ()) m2 =>
    m = m2 ∧ piBv.toNat ≤ profile.length ∧
    (∀ (j : Nat) (hj : j < profile.length), j < piBv.toNat →
      let pr := profile[j]'hj
      (pr.wu * pr.wu + pr.wv * pr.wv) * (fr.curvNum * fr.curvNum) <
        (pr.w * pr.w) * ((curvDen : Int) * (curvDen : Int)))
  let FbInRank : Tup Val [i64] → Nat := fun (piBv, ()) => profile.length - piBv.toNat
  apply ffp_wp_while_id FbInRank FbInInv
  · intro J hJ; exact hJ _ m ⟨rfl, by simp, fun _ _ hj => by simp at hj⟩
  rintro Jfi ⟨piBv, ⟨⟩⟩ m2 ⟨rfl, hpiLe, hFbPrevP⟩ hJfi
  apply ffp_wp_jnz_ult
  · intro hpiLt'; dsimp only [Arg.val] at hpiLt'; rw [ffp_bv64_ofNat_toNat hn64] at hpiLt'
    have hpiLt : piBv.toNat < profile.length := hpiLt'
    let pr := profile[piBv.toNat]'hpiLt
    have hprV := hAllPr pr (List.getElem_mem hpiLt)
    rcases hPrRo.2 piBv.toNat hpiLt with ⟨_, lwu, lwv, lw, _⟩
    have hPAddr : prPtr + piBv * 32 = prPtr + BitVec.ofNat 64 (32 * piBv.toNat) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      have h32 : (32 : BitVec 64).toNat = 32 := rfl
      rw [BitVec.toNat_mul, h32, Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]
      omega
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_load64_at hPAddr lwu
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 8#64 hPAddr) lwv
    apply ffp_wp_mul_vi; apply ffp_wp_add_vv; apply ffp_wp_add_vi
    apply ffp_wp_load64_at (hOff _ _ 16#64 hPAddr) lw
    apply ffp_wp_mul_vv; apply ffp_wp_mul_vv; apply ffp_wp_add_vv; apply ffp_wp_mul_vv
    apply ffp_wp_call4_vvvv hCmp; dsimp only [brepFfpCmpMulU64Spec]
    have hFbIff := ffp_pipe_foldback_iff hprV.2.1 hprV.2.2 hprV.1 hFrV.1 hFrV.2 hcdLo hcdHi
    apply ffp_wp_jnz_ne
    · intro hBad; dsimp only [Arg.val] at hBad
      exact hFail pr (List.getElem_mem hpiLt) (fun hlt => by
        rw [ite_eq_left (hFbIff.mpr hlt)] at hBad; exact hBad rfl)
    intro hOk'; dsimp only [Arg.val] at hOk'
    have hOk : (pr.wu * pr.wu + pr.wv * pr.wv) * (fr.curvNum * fr.curvNum) <
        (pr.w * pr.w) * ((curvDen : Int) * (curvDen : Int)) :=
      hFbIff.mp (Classical.byContradiction fun hnot => by
        rw [ite_eq_right hnot] at hOk'; split at hOk' <;> exact absurd hOk' (by decide))
    apply ffp_wp_add_vi
    have hpi1 : (piBv + 1).toNat = piBv.toNat + 1 := by
      rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
    refine hJfi _ m (by dsimp only [FbInRank, vals, Arg.val]; omega)
      ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun j hj hlt => ?_⟩
    dsimp only [vals, Arg.val] at hlt
    by_cases hlt0 : j < piBv.toNat
    · exact hFbPrevP j hj hlt0
    have heq : j = piBv.toNat := by omega
    subst heq; exact hOk
  intro hpiDone; dsimp only [Arg.val] at hpiDone; rw [ffp_bv64_ofNat_toNat hn64] at hpiDone
  have hpiEq : piBv = BitVec.ofNat 64 profile.length := BitVec.eq_of_toNat_eq (by
    rw [ffp_bv64_ofNat_toNat hn64]; omega)
  apply ffp_wp_add_vi; rw [hpiEq]
  exact hNext (fun pr hpr => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpr; exact hFbPrevP j hj (by omega))

private theorem ffp_pipe_step_bv1 {bv : BitVec 64} {n : Nat} (hlt : bv.toNat < n)
    (hn : n < 2 ^ 64) : (bv + 1).toNat = bv.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem ffp_pipe_ctrl_split {dstPtr pBv : BitVec 64} {sts : List FfpRatPt3}
    {mSt nPts du mode k sIdx a : Nat} {RestF : Mem 64 → Prop} {ma : Mem 64}
    (hma : (FfpPatchAt (dstPtr + pBv * 768)
        (ffpPipePatchWith sts mSt nPts du mode k sIdx pBv.toNat a) ⋆ RestF) ma) :
    let dv := if mode = ffpModeCubic then 3 else 1
    (FfpRatPt3ArrayAt (dstPtr + pBv * 768 + 256#64)
       (ffpColCtrlPrefix sts mSt nPts du mode k sIdx a) ⋆
     (FfpPatchHdrAt (dstPtr + pBv * 768) du dv pBv.toNat (2 * (du + 1)) (2 * (dv + 1))
        (ffpSpanSeamFlags mSt mode k) 0 0 ⋆
      FfpBox3At (dstPtr + pBv * 768 + 64#64)
        (ffpPipePatchWith sts mSt nPts du mode k sIdx pBv.toNat a).aabb ⋆
      FfpKnotsAt (dstPtr + pBv * 768 + 128#64) (ffpClampedKnots du) ⋆
      FfpKnotsAt (dstPtr + pBv * 768 + 192#64) (ffpClampedKnots dv) ⋆ RestF)) ma := by
  obtain ⟨mP0, mRF, hu0, hdj0, ⟨_, hSub0⟩, hRF⟩ := sep_iff.mp hma
  have h1 := sep_iff.mpr ⟨mP0, mRF, hu0, hdj0, hSub0, hRF⟩
  dsimp only [ffpPipePatchWith] at h1 ⊢; fperm h1

private theorem ffp_pipe_ctrl_recomb {dstPtr pBv : BitVec 64} {sts : List FfpRatPt3}
    {mSt nPts du mode k sIdx a : Nat} {RestF : Mem 64 → Prop} {ma1 : Mem 64}
    (hm :
      let dv := if mode = ffpModeCubic then 3 else 1
      (FfpRatPt3ArrayAt (dstPtr + pBv * 768 + 256#64)
         (ffpColCtrlPrefix sts mSt nPts du mode k sIdx (a + 1)) ⋆
       (FfpPatchHdrAt (dstPtr + pBv * 768) du dv pBv.toNat (2 * (du + 1)) (2 * (dv + 1))
          (ffpSpanSeamFlags mSt mode k) 0 0 ⋆
        FfpBox3At (dstPtr + pBv * 768 + 64#64)
          (ffpPipePatchWith sts mSt nPts du mode k sIdx pBv.toNat a).aabb ⋆
        FfpKnotsAt (dstPtr + pBv * 768 + 128#64) (ffpClampedKnots du) ⋆
        FfpKnotsAt (dstPtr + pBv * 768 + 192#64) (ffpClampedKnots dv) ⋆
        RestF)) ma1) :
    (FfpPatchAt (dstPtr + pBv * 768)
      (ffpPipePatchWith sts mSt nPts du mode k sIdx pBv.toNat (a + 1)) ⋆ RestF) ma1 := by
  obtain ⟨mP', mRF', hu', hdj', hSub', hRF'⟩ := sep_iff.mp (by
    dsimp only [ffpPipePatchWith] at hm ⊢
    fperm hm : ((FfpPatchHdrAt (dstPtr + pBv * 768) du _ pBv.toNat _ _ _ 0 0 ⋆
      FfpBox3At (dstPtr + pBv * 768 + 64#64) _ ⋆
      FfpKnotsAt (dstPtr + pBv * 768 + 128#64) _ ⋆
      FfpKnotsAt (dstPtr + pBv * 768 + 192#64) _ ⋆
      FfpRatPt3ArrayAt (dstPtr + pBv * 768 + 256#64) _) ⋆ RestF) ma1)
  exact sep_iff.mpr ⟨mP', mRF', hu', hdj', ⟨by simp [ffpColCtrlPrefix], hSub'⟩, hRF'⟩

public theorem brep_ffp_pipe_sweep_frames_wp (Γ : Env)
    (hCmp : Γ.Has "brep_ffp_cmp_mul_u64" brepFfpCmpMulU64Spec)
    (hFrame : Γ.Has "brep_ffp_check_frame" brepFfpCheckFrameSpec)
    (hInit : Γ.Has "brep_ffp_init_patch_meta" brepFfpInitPatchMetaSpec)
    (hCol : Γ.Has "brep_ffp_write_pipe_col" brepFfpWritePipeColSpec)
    (hAabb : Γ.Has "brep_ffp_compute_patch_aabb" brepFfpComputePatchAabbSpec) :
    ∀ xs m Q X, brepFfpPipeSweepFramesSpec xs m Q X →
      Func.wp Γ brep_ffp_pipe_sweep_frames.body xs m Q X := by
  dsimp only [brep_ffp_pipe_sweep_frames]
  rintro ⟨inpPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨frPtr, prPtr, dstPtr, frames, profile, du, curvDen, mode, pad, cap, cnt0, pad0, R,
     hm, hRoR, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hInRo := ffp_pipeInRoAt_frame hm (fun mR hr => (hRoR mR hr).1)
  have hFrRo := ffp_frameRoArrayAt_frame hm (fun mR hr => (hRoR mR hr).2.1)
  have hPrRo := ffp_ratPt2RoArrayAt_frame hm (fun mR hr => (hRoR mR hr).2.2)
  obtain ⟨hcap64, hcnt64, hpad64, ldstPtr, lcap⟩ :=
    ffp_patchBufAt_unpack (by fperm hm : (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ _) m)
  have hMem : FfpHoldQ ((FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆
    R) m) :=
    ⟨hm⟩
  rcases hInRo with ⟨hm64, hn64, hdu64, hcd64, hmode64, hpadIn64,
    lfrPtr, lm, lprPtr, ln, ldu, lcd, lmode, _⟩
  let mSt := frames.length; let nPts := profile.length
  have hFail6 : ¬ (FfpPipeValid frames profile du curvDen mode ∧
      (mSt - 1) * ffpLoopSegCount nPts du ≤ cap) → Q (6#64, ()) m := fun hNot =>
    hQ.val 6#64 m (Or.inr (Or.inr (Or.inl rfl))) (ffp_fail6_iff hNot)
      (fun h => absurd h (by decide)) (fun _ => ⟨cnt0, hMem.val⟩)
  have hFail5 : ¬ (FfpPipeValid frames profile du curvDen mode ∧
      (mSt - 1) * ffpLoopSegCount nPts du ≤ cap) → Q (5#64, ()) m := fun hNot =>
    hQ.val 5#64 m (Or.inr (Or.inl rfl)) (ffp_fail5_iff hNot)
      (fun h => absurd h (by decide)) (fun _ => ⟨cnt0, hMem.val⟩)
  have hFail7 : ¬ (FfpPipeValid frames profile du curvDen mode ∧
      (mSt - 1) * ffpLoopSegCount nPts du ≤ cap) → Q (7#64, ()) m := fun hNot =>
    hQ.val 7#64 m (Or.inr (Or.inr (Or.inr rfl))) (ffp_fail7_iff hNot)
      (fun h => absurd h (by decide)) (fun _ => ⟨cnt0, hMem.val⟩)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h3N : (3 : BitVec 64).toNat = 3 := rfl
  have h64N : (64 : BitVec 64).toNat = 64 := rfl; have h192N : (192 : BitVec 64).toNat = 192 := rfl
  have hCurvN : (1048576 : BitVec 64).toNat = 1048576 := rfl
  apply ffp_wp_add_vi; apply ffp_wp_load64 lm; apply ffp_wp_add_vi; apply ffp_wp_load64 ln
  apply ffp_wp_add_vi; apply ffp_wp_load64 ldu; apply ffp_wp_add_vi; apply ffp_wp_load64 lcd
  apply ffp_wp_add_vi; apply ffp_wp_load64 lmode
  apply ffp_wp_jnz_ult
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hm64, h2N] at h
    exact hFail6 (fun ⟨hv, _⟩ => by have := hv.1; omega)
  intro hm2'; dsimp only [Arg.val] at hm2'; rw [ffp_bv64_ofNat_toNat hm64, h2N] at hm2'
  apply ffp_wp_jnz_ugt
  · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hm64, h64N] at h
    exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.1; unfold ffpMaxStations at this; omega)
  intro hmMax'; dsimp only [Arg.val] at hmMax'; rw [ffp_bv64_ofNat_toNat hm64, h64N] at hmMax'
  have hmLo : 2 ≤ mSt := by omega
  have hmB64 : mSt ≤ 64 := by omega
  have hmHi : mSt ≤ ffpMaxStations := hmB64
  apply ffp_wp_join_id (ts := []) (P := fun () m' => m = m' ∧ (du = 1 ∨ du = 3))
  · rintro ⟨⟩ m' ⟨rfl, hduC⟩
    apply ffp_wp_jnz_ugt
    · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hmode64, h1N] at h
      exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.2.2.1; unfold ffpModeCubic at this; omega)
    intro hmodeOk'; dsimp only [Arg.val] at hmodeOk'
    rw [ffp_bv64_ofNat_toNat hmode64, h1N] at hmodeOk'
    have hmodeOk : mode ≤ ffpModeCubic := by unfold ffpModeCubic; omega
    apply ffp_wp_jnz_ult
    · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hcd64, h1N] at h
      exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.2.2.2.1; omega)
    intro hcd1'; dsimp only [Arg.val] at hcd1'; rw [ffp_bv64_ofNat_toNat hcd64, h1N] at hcd1'
    apply ffp_wp_jnz_ugt
    · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hcd64, hCurvN] at h
      exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.2.2.2.2.1; unfold ffpCurvMax at this; omega)
    intro hcdM'; dsimp only [Arg.val] at hcdM'; rw [ffp_bv64_ofNat_toNat hcd64, hCurvN] at hcdM'
    have hcdLo : 1 ≤ curvDen := by omega
    have hcdHi : curvDen ≤ ffpCurvMax := by unfold ffpCurvMax; omega
    apply ffp_wp_jnz_ult
    · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hn64, h3N] at h
      exact hFail6 (fun ⟨hv, _⟩ => by have := hv.2.2.2.2.2.2.1; omega)
    intro hn3'; dsimp only [Arg.val] at hn3'; rw [ffp_bv64_ofNat_toNat hn64, h3N] at hn3'
    apply ffp_wp_jnz_ugt
    · intro h; dsimp only [Arg.val] at h; rw [ffp_bv64_ofNat_toNat hn64, h192N] at h
      exact hFail6 (fun ⟨hv, _⟩ => by
        have := hv.2.2.2.2.2.2.2.1; unfold ffpMaxLoopPts at this; omega)
    intro hnMax'; dsimp only [Arg.val] at hnMax'; rw [ffp_bv64_ofNat_toNat hn64, h192N] at hnMax'
    have hnLo : 3 ≤ nPts := by omega
    have hnB192 : nPts ≤ 192 := by omega
    have hnHi : nPts ≤ ffpMaxLoopPts := hnB192; let nSegs := ffpLoopSegCount nPts du
    have hnSegsLe : nSegs ≤ nPts := ffp_loopSegCount_lt hnHi hduC
    have hTotPatB : (mSt - 1) * nSegs ≤ 64 * 192 := Nat.mul_le_mul (by omega) (by omega)
    apply ffp_wp_join_id (ts := [i64])
      (P := fun (nSegsBv, ()) m' => m = m' ∧ (du = 3 → nPts % 3 = 0) ∧
        nSegsBv = BitVec.ofNat 64 nSegs)
    · rintro ⟨nSegsBv, ⟨⟩⟩ m' ⟨rfl, hMod3, rfl⟩
      have hTotPatchesBv : (BitVec.ofNat 64 mSt - 1) * BitVec.ofNat 64 nSegs =
          BitVec.ofNat 64 ((mSt - 1) * nSegs) := by
        apply BitVec.eq_of_toNat_eq
        have hsub : (2 ^ 64 - 1 + mSt) % 2 ^ 64 = mSt - 1 := by omega
        rw [BitVec.toNat_mul, BitVec.toNat_sub, ffp_bv64_ofNat_toNat hm64, h1N,
          ffp_bv64_ofNat_toNat (by omega), hsub,
          Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]
      apply ffp_wp_sub_vi; apply ffp_wp_mul_vv
      apply ffp_wp_add_vi; apply ffp_wp_load64 lcap
      rw [hTotPatchesBv]
      apply ffp_wp_jnz_ult
      · intro hCapBad; dsimp only [Arg.val] at hCapBad
        rw [ffp_bv64_ofNat_toNat hcap64, ffp_bv64_ofNat_toNat (by omega)] at hCapBad
        exact hFail5 (fun ⟨_, hle⟩ => by dsimp only [nSegs] at hCapBad; omega)
      intro hCapOk'; dsimp only [Arg.val] at hCapOk'
      rw [ffp_bv64_ofNat_toNat hcap64, ffp_bv64_ofNat_toNat (by omega)] at hCapOk'
      have hCapOk : (mSt - 1) * nSegs ≤ cap := by omega
      apply ffp_wp_load64 lfrPtr
      have hOff : ∀ (a b c : BitVec 64), a = b → a + c = b + c := fun _ _ _ h => congrArg (· + _) h
      -- Loop 1: check all frames + curv_num
      let FrInv : Tup Val [i64] → Mem 64 → Prop := fun (fkBv, ()) m1 =>
        m = m1 ∧ fkBv.toNat ≤ mSt ∧
        (∀ (j : Nat) (hj : j < frames.length), j < fkBv.toNat →
          FfpFrameOk (frames[j]'hj) ∧ 0 ≤ (frames[j]'hj).curvNum ∧
            (frames[j]'hj).curvNum ≤ (ffpCurvMax : Int))
      let FrRank : Tup Val [i64] → Nat := fun (fkBv, ()) => mSt - fkBv.toNat
      apply ffp_wp_while_id FrRank FrInv
      · intro J hJ; exact hJ _ m ⟨rfl, by simp, fun _ _ hj => by simp at hj⟩
      rintro Jf ⟨fkBv, ⟨⟩⟩ m1 ⟨rfl, hfkLe, hPrevF⟩ hJf
      apply ffp_wp_jnz_ult
      · intro hfkLt'; dsimp only [Arg.val] at hfkLt'; rw [ffp_bv64_ofNat_toNat hm64] at hfkLt'
        have hfk1 := ffp_pipe_step_bv1 hfkLt' hm64
        exact ffp_wp_pipe_loop1_body hFrame hFrRo hmB64 hfkLt'
          (fun hNot => hFail6 (fun ⟨hv, _⟩ =>
            hNot (hv.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hfkLt'))))
          (fun hOk => hJf _ m (by dsimp only [FrRank, vals, Arg.val]; omega)
            ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun j hj hlt => by
              dsimp only [vals, Arg.val] at hlt
              by_cases h0 : j < fkBv.toNat
              · exact hPrevF j hj h0
              have heq : j = fkBv.toNat := by omega
              subst heq; exact hOk⟩)
      intro hfkDone; dsimp only [Arg.val] at hfkDone; rw [ffp_bv64_ofNat_toNat hm64] at hfkDone
      have hAllFr : ∀ fr ∈ frames, FfpFrameOk fr ∧ 0 ≤ fr.curvNum ∧
        fr.curvNum ≤ (ffpCurvMax : Int) := fun fr hfr => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfr; exact hPrevF j hj (by omega)
      apply ffp_wp_add_vi; apply ffp_wp_load64 lprPtr
      let PrInv : Tup Val [i64] → Mem 64 → Prop := fun (piBv, ()) m1 =>
        m = m1 ∧ piBv.toNat ≤ nPts ∧
        (∀ (j : Nat) (hj : j < profile.length), j < piBv.toNat → FfpPipeProfPtValid (profile[j]'hj))
      let PrRank : Tup Val [i64] → Nat := fun (piBv, ()) => nPts - piBv.toNat
      apply ffp_wp_while_id PrRank PrInv
      · intro J hJ; exact hJ _ m ⟨rfl, by simp, fun _ _ hj => by simp at hj⟩
      rintro Jp ⟨piBv, ⟨⟩⟩ m1 ⟨rfl, hpiLe, hPrevP⟩ hJp
      apply ffp_wp_jnz_ult
      · intro hpiLt'; dsimp only [Arg.val] at hpiLt'; rw [ffp_bv64_ofNat_toNat hn64] at hpiLt'
        have hpi1 := ffp_pipe_step_bv1 hpiLt' hn64
        exact ffp_wp_pipe_loop2_body hPrRo hnB192 hpiLt'
          (fun hNot => hFail6 (fun ⟨hv, _⟩ =>
            hNot (hv.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hpiLt'))))
          (fun hOk => hJp _ m (by dsimp only [PrRank, vals, Arg.val]; omega)
            ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun j hj hlt => by
              dsimp only [vals, Arg.val] at hlt
              by_cases h0 : j < piBv.toNat
              · exact hPrevP j hj h0
              have heq : j = piBv.toNat := by omega
              subst heq; exact hOk⟩)
      intro hpiDone; dsimp only [Arg.val] at hpiDone; rw [ffp_bv64_ofNat_toNat hn64] at hpiDone
      have hAllPr : ∀ pr ∈ profile, FfpPipeProfPtValid pr := fun pr hpr => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpr; exact hPrevP j hj (by omega)
      apply ffp_wp_mul_vv
      let FbOutInv : Tup Val [i64, i64] → Mem 64 → Prop := fun (fkBv, _, ()) m1 =>
        m = m1 ∧ fkBv.toNat ≤ mSt ∧
        (∀ (f : Nat) (hf : f < frames.length), f < fkBv.toNat →
          ∀ pr ∈ profile,
            (pr.wu * pr.wu + pr.wv * pr.wv) * ((frames[f]'hf).curvNum * (frames[f]'hf).curvNum) <
              (pr.w * pr.w) * ((curvDen : Int) * (curvDen : Int)))
      let FbOutRank : Tup Val [i64, i64] → Nat := fun (fkBv, _, ()) => mSt - fkBv.toNat
      apply ffp_wp_while_id FbOutRank FbOutInv
      · intro J hJ; exact hJ _ m ⟨rfl, by simp, fun _ _ hf => by simp at hf⟩
      rintro Jfo ⟨fkBv, _piOld, ⟨⟩⟩ m1 ⟨rfl, hfkLe, hFbPrevF⟩ hJfo
      apply ffp_wp_jnz_ult
      · intro hfkLt'; dsimp only [Arg.val] at hfkLt'; rw [ffp_bv64_ofNat_toNat hm64] at hfkLt'
        have hfk1 := ffp_pipe_step_bv1 hfkLt' hm64
        have hFrV := (hAllFr _ (List.getElem_mem hfkLt')).2
        exact ffp_wp_pipe_loop3_body hCmp hFrRo hPrRo hmB64 hnB192 hcdLo hcdHi hfkLt' hFrV hAllPr
          (fun pr hpr hNot => hFail7 (fun ⟨hv, _⟩ =>
            hNot (hv.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hfkLt') pr hpr)))
          (fun hOk => hJfo _ m (by dsimp only [FbOutRank, vals, Arg.val]; omega)
            ⟨rfl, by dsimp only [vals, Arg.val]; omega, fun f hf hlt pr hpr => by
              dsimp only [vals, Arg.val] at hlt
              by_cases h0 : f < fkBv.toNat
              · exact hFbPrevF f hf h0 pr hpr
              have heq : f = fkBv.toNat := by omega
              subst heq; exact hOk pr hpr⟩)
      intro hfkDone; dsimp only [Arg.val] at hfkDone; rw [ffp_bv64_ofNat_toNat hm64] at hfkDone
      have hNoFb : FfpPipeNoFoldback frames profile curvDen := fun fr hfr pr hpr => by
        obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hfr
        exact hFbPrevF f hf (by omega) pr hpr
      let sts := ffpPipeStations frames profile
      have hStsLen : sts.length = mSt * nPts := ffp_pipeStations_len_wp frames profile
      have hStsBnd := ffp_pipeStations_bnd_wp (fun fr h => (hAllFr fr h).1) hAllPr
      let dv := if mode = ffpModeCubic then 3 else 1
      apply ffp_wp_join_id (ts := [i64])
        (P := fun (dvBv, ()) m' => m = m' ∧ dvBv = BitVec.ofNat 64 dv)
      · rintro ⟨dvBv, ⟨⟩⟩ m' ⟨rfl, rfl⟩
        apply ffp_wp_load64 ldstPtr
        -- Production loops (k, s_idx, a)
        let KInv : Tup Val [i64, i64] → Mem 64 → Prop := fun (pidBv, kBv, ()) ml =>
          kBv.toNat ≤ mSt - 1 ∧ pidBv.toNat = kBv.toNat * nSegs ∧
          (mode = ffpModeCubic → ∀ k', k' < kBv.toNat → FfpPipeCubOk frames mSt k') ∧
          (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
           FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo sts mSt nPts du mode kBv.toNat 0) ⋆
           FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * pidBv.toNat)) (cap - pidBv.toNat) ⋆
           R) ml
        let KRank : Tup Val [i64, i64] → Nat := fun (_, kBv, ()) => mSt - 1 - kBv.toNat
        apply ffp_wp_while_id KRank KInv
        · intro J hJ
          exact hJ _ m ⟨by simp, by simp, fun _ _ hk' => by simp at hk', by
            dsimp only [vals, Arg.val]; rw [h0N]
            simp only [ffpLoftPatchesUpTo_zero, FfpPatchArrayAt, Nat.mul_zero,
              BitVec.add_zero, Nat.sub_zero, sep_emp]
            exact hMem.val⟩
        rintro Jk ⟨pidBv, kBv, ⟨⟩⟩ ml ⟨hkLe, hpidEq, hCubPrevK, hml⟩ hJk
        apply ffp_wp_add_vi; apply ffp_wp_jnz_ult
        · intro hkLt'; dsimp only [Arg.val] at hkLt'
          have hkLt : kBv.toNat + 1 < mSt := by
            rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega),
              ffp_bv64_ofNat_toNat hm64] at hkLt'; exact hkLt'
          apply ffp_wp_join_id (ts := [i64])
            (P := fun (sfBv, ()) ml' => ml = ml' ∧
              sfBv = BitVec.ofNat 64 (ffpSpanSeamFlags mSt mode kBv.toNat))
          · rintro ⟨sfBv, ⟨⟩⟩ ml' ⟨rfl, rfl⟩
            let SInv : Tup Val [i64, i64] → Mem 64 → Prop := fun (pBv, sBv, ()) ms =>
              sBv.toNat ≤ nSegs ∧ pBv.toNat = kBv.toNat * nSegs + sBv.toNat ∧
              (mode = ffpModeCubic → 0 < sBv.toNat → FfpPipeCubOk frames mSt kBv.toNat) ∧
              (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
               FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo sts mSt nPts du mode kBv.toNat
                 sBv.toNat) ⋆
               FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * pBv.toNat)) (cap - pBv.toNat) ⋆
               R) ms
            let SRank : Tup Val [i64, i64] → Nat := fun (_, sBv, ()) => nSegs - sBv.toNat
            apply ffp_wp_while_id SRank SInv
            · intro J hJ
              exact hJ _ ml ⟨by simp, by dsimp only [vals, Arg.val]; rw [h0N]; omega,
                fun _ hs' => by simp at hs',
                by dsimp only [vals, Arg.val]; rw [h0N]; exact hml⟩
            rintro Js ⟨pBv, sBv, ⟨⟩⟩ ms ⟨hsLe, hpEq, hCubPrevS, hms⟩ hJs
            apply ffp_wp_jnz_ult
            · intro hsLt'; dsimp only [Arg.val] at hsLt'
              rw [ffp_bv64_ofNat_toNat (by omega)] at hsLt'
              have hpLtTot : pBv.toNat < (mSt - 1) * nSegs := by
                have h1 := Nat.mul_le_mul_right nSegs (show kBv.toNat + 1 ≤ mSt - 1 by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have hpLtCap : pBv.toNat < cap := by omega
              have hPpAddr : dstPtr + pBv * 768 =
                  dstPtr + BitVec.ofNat 64 (768 * pBv.toNat) := by
                have := ffp_patch_ptr_mul dstPtr (k := pBv.toNat) (by omega)
                rwa [BitVec.ofNat_toNat] at this
              rw [ffp_patchSlots_peel (by omega : 0 < cap - pBv.toNat),
                ffp_patch_ptr_step dstPtr pBv.toNat] at hms
              let RestF : Mem 64 → Prop :=
                FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆
                FfpPatchArrayAt dstPtr (ffpLoftPatchesUpTo sts mSt nPts du mode kBv.toNat
                  sBv.toNat) ⋆
                FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * (pBv.toNat + 1)))
                  (cap - pBv.toNat - 1) ⋆ R
              apply ffp_wp_mul_vi; apply ffp_wp_add_vv
              apply ffp_wp_call5_vvvvv hInit
              refine ⟨RestF,
                by rw [ffp_bv64_ofNat_toNat hdu64]; rcases hduC with rfl | rfl <;> omega,
                by rw [ffp_bv64_ofNat_toNat hdu64]; rcases hduC with rfl | rfl <;> omega,
                by
                  rw [ffp_bv64_ofNat_toNat (by dsimp only [dv]; split <;> omega)]
                  dsimp only [dv]; split <;> omega,
                by
                  rw [ffp_bv64_ofNat_toNat (by dsimp only [dv]; split <;> omega)]
                  dsimp only [dv]; split <;> omega,
                by rw [hPpAddr]; fperm hms, fun mInit hmInit => ?_⟩
              have hduNat : (BitVec.ofNat 64 du).toNat = du := ffp_bv64_ofNat_toNat hdu64
              have hdvNat : (BitVec.ofNat 64 dv).toNat = dv :=
                ffp_bv64_ofNat_toNat (by dsimp only [dv]; split <;> omega)
              have hsfNat : (BitVec.ofNat 64 (ffpSpanSeamFlags mSt mode kBv.toNat)).toNat =
                  ffpSpanSeamFlags mSt mode kBv.toNat :=
                ffp_bv64_ofNat_toNat (by
                  unfold ffpSpanSeamFlags ffpSeamClosedU ffpSeamC1VPrev ffpSeamC1VNext
                  split <;> (try split) <;> (try split) <;> decide)
              rw [hduNat, hdvNat, hsfNat] at hmInit
              let PatchWith (a : Nat) : FfpPatch :=
                ffpPipePatchWith sts mSt nPts du mode kBv.toNat sBv.toNat pBv.toNat a
              let AInv : Tup Val [i64] → Mem 64 → Prop := fun (aBv, ()) ma =>
                aBv.toNat ≤ du + 1 ∧
                (mode = ffpModeCubic → 0 < aBv.toNat → FfpPipeCubOk frames mSt kBv.toNat) ∧
                (FfpPatchAt (dstPtr + pBv * 768) (PatchWith aBv.toNat) ⋆ RestF) ma
              let ARank : Tup Val [i64] → Nat := fun (aBv, ()) => du + 1 - aBv.toNat
              apply ffp_wp_while_id ARank AInv
              · intro J hJ
                exact hJ _ mInit ⟨by simp, fun _ ha' => by simp at ha',
                  by dsimp only [PatchWith, ffpPipePatchWith, vals, Arg.val]
                     rw [h0N, ffpColCtrlPrefix_zero]; exact hmInit⟩
              rintro Ja ⟨aBv, ⟨⟩⟩ ma ⟨haLe, hCubPrevA, hma⟩ hJa
              apply ffp_wp_jnz_ule
              · intro haLeDu; dsimp only [Arg.val] at haLeDu; rw [hduNat] at haLeDu
                let rawIdx := sBv.toNat * du + aBv.toNat
                let pi := if rawIdx < nPts then rawIdx else rawIdx - nPts
                have hRawLt : rawIdx < 2 * nPts := by
                  dsimp only [rawIdx, nSegs, ffpLoopSegCount] at hsLt' ⊢
                  rcases hduC with rfl | rfl <;> simp at hsLt' <;> omega
                have hPiLt : pi < nPts := by dsimp only [pi]; split <;> omega
                have hRawBv : sBv * BitVec.ofNat 64 du + aBv = BitVec.ofNat 64 rawIdx := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_mul, hduNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    ffp_bv64_ofNat_toNat (by omega)]
                apply ffp_wp_mul_vv; apply ffp_wp_add_vv
                rw [hRawBv]
                apply ffp_wp_join_id (ts := [i64])
                  (P := fun (piBv, ()) ma' => ma = ma' ∧ piBv = BitVec.ofNat 64 pi)
                · rintro ⟨piBv, ⟨⟩⟩ ma' ⟨rfl, rfl⟩
                  let NonCtrl : Mem 64 → Prop :=
                    FfpPatchHdrAt (dstPtr + pBv * 768) du dv pBv.toNat
                      (2 * (du + 1)) (2 * (dv + 1)) (ffpSpanSeamFlags mSt mode kBv.toNat) 0 0 ⋆
                    FfpBox3At (dstPtr + pBv * 768 + 64#64) (PatchWith aBv.toNat).aabb ⋆
                    FfpKnotsAt (dstPtr + pBv * 768 + 128#64) (ffpClampedKnots du) ⋆
                    FfpKnotsAt (dstPtr + pBv * 768 + 192#64) (ffpClampedKnots dv) ⋆ RestF
                  have hCtrlA : (FfpRatPt3ArrayAt (dstPtr + pBv * 768 + 256#64)
                      (ffpColCtrlPrefix sts mSt nPts du mode kBv.toNat sBv.toNat aBv.toNat) ⋆
                      NonCtrl) ma := ffp_pipe_ctrl_split hma
                  apply ffp_wp_mul_vi; apply ffp_wp_add_vv
                  apply ffp_wp_call5_vvvvv hCol
                  refine ⟨frPtr, prPtr, frames, profile, du, curvDen, mode, pad,
                    ffpColCtrlPrefix sts mSt nPts du mode kBv.toNat sBv.toNat aBv.toNat,
                    NonCtrl, by dsimp only; rcases hduC with rfl | rfl <;> omega,
                    hmLo, hmHi, hnLo, hnHi, hmodeOk, hkLt,
                    by rw [ffp_bv64_ofNat_toNat (by omega)]; exact hPiLt,
                    fun fr h => (hAllFr fr h).1, hAllPr,
                    by simp [ffpColCtrlPrefix], hCtrlA,
                    fun mR hR => ?_, fun rcC ma1 hrcC hrcCIff hCOk hCFail => ?_⟩
                  · have hR' := ffp_sep_pull_r (by dsimp only [NonCtrl, RestF] at hR; exact hR)
                    exact ⟨ffp_pipeInRoAt_frame hR' (fun m0 h0 => (hRoR m0 h0).1),
                      ffp_frameRoArrayAt_frame hR' (fun m0 h0 => (hRoR m0 h0).2.1),
                      ffp_ratPt2RoArrayAt_frame hR' (fun m0 h0 => (hRoR m0 h0).2.2)⟩
                  have hpiBvNat : (BitVec.ofNat 64 pi).toNat = pi := ffp_bv64_ofNat_toNat (by omega)
                  rw [hpiBvNat] at hCOk
                  apply ffp_wp_jnz_ne
                  · intro hNe1; dsimp only [Arg.val] at hNe1
                    have hNotW : ¬ (mode = ffpModeRuled ∨ FfpPipeCubOk frames mSt kBv.toNat) :=
                      fun hw => hNe1 (hrcCIff.mpr hw)
                    have hNotValid : ¬ (FfpPipeValid frames profile du curvDen mode ∧
                        (mSt - 1) * nSegs ≤ cap) := fun ⟨hv, _⟩ => by
                      have hModeCub : mode = ffpModeCubic := by
                        have hne : mode ≠ ffpModeRuled := fun h0 => hNotW (Or.inl h0)
                        unfold ffpModeRuled ffpModeCubic at *; omega
                      exact hNotW (Or.inr (hv.2.2.2.2.2.2.2.2.2.2.2.2 hModeCub kBv.toNat hkLt))
                    have hmaFail := hCFail hNe1
                    have hPidEq : BitVec.ofNat 64 pBv.toNat = pBv := by simp [BitVec.ofNat_toNat]
                    have hMerged := ffp_pipe_fail_merge hpEq hpLtCap
                      (by rw [hPidEq]; exact hPpAddr) (by rw [hPidEq]; exact hmaFail)
                    exact hQ.val 6#64 ma1 (Or.inr (Or.inr (Or.inl rfl))) (ffp_fail6_iff hNotValid)
                      (fun h => absurd h (by decide)) (fun _ => ⟨cnt0, hMerged⟩)
                  intro hEq1; dsimp only [Arg.val] at hEq1
                  have hWOk := hrcCIff.mp hEq1
                  have hmaOk := hCOk hEq1
                  rw [ffpColCtrlPrefix_step sts mSt nPts du mode kBv.toNat sBv.toNat aBv.toNat]
                    at hmaOk
                  apply ffp_wp_add_vi
                  have ha1 : (aBv + 1).toNat = aBv.toNat + 1 := by
                    rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
                  refine hJa _ ma1 (by dsimp only [ARank, vals, Arg.val]; omega)
                    ⟨by dsimp only [vals, Arg.val]; omega,
                     fun hCub _ => hWOk.resolve_left (by rw [hCub]; decide), ?_⟩
                  dsimp only [vals, Arg.val]; rw [ha1]
                  exact ffp_pipe_ctrl_recomb hmaOk
                intro Jpi hJpi
                exact ffp_wp_wrap_pi (by omega) hn64 (hJpi _ ma ⟨rfl, rfl⟩)
              intro haDone; dsimp only [Arg.val] at haDone; rw [hduNat] at haDone
              have haEq : aBv.toNat = du + 1 := by omega
              rw [haEq] at hma hCubPrevA
              have hRawValid : FfpPatchValid (PatchWith (du + 1)) :=
                ffp_pipe_patch_valid_full hduC hmodeOk hmLo hkLt hsLt'
                  (fun fr h => (hAllFr fr h).1) hAllPr
                  (fun hCub => hCubPrevA hCub (by rcases hduC with rfl | rfl <;> omega))
              apply ffp_wp_mul_vi; apply ffp_wp_add_vv
              apply ffp_wp_call1_v hAabb
              refine ⟨PatchWith (du + 1), RestF, hma, fun rcA mA hrcA hrcAIff hAOk _ => ?_⟩
              apply ffp_wp_jnz_ne
              · intro hNe1; dsimp only [Arg.val] at hNe1; exact absurd (hrcAIff.mpr hRawValid) hNe1
              intro hEq1; dsimp only [Arg.val] at hEq1
              have hmA := hAOk hEq1
              have hDonePt : { PatchWith (du + 1) with aabb := ffpComputePatchAabb (PatchWith (du +
                1)) } =
                  ffpLoftPatch sts mSt nPts du mode kBv.toNat sBv.toNat := by
                unfold ffpLoftPatch PatchWith ffpPipePatchWith; dsimp only [dv]
                rw [ffpColCtrlPrefix_full, hpEq]
              rw [hDonePt, hPpAddr] at hmA
              apply ffp_wp_add_vi; apply ffp_wp_add_vi
              have hp1 : (pBv + 1).toNat = pBv.toNat + 1 := by
                rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
              have hs1 : (sBv + 1).toNat = sBv.toNat + 1 := by
                rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
              refine hJs _ mA (by dsimp only [SRank, vals, Arg.val]; omega)
                ⟨by dsimp only [vals, Arg.val]; omega, by dsimp only [vals, Arg.val]; omega,
                 fun hCub _ => hCubPrevA hCub (by omega), ?_⟩
              dsimp only [vals, Arg.val]; rw [hp1, hs1]
              exact ffp_pipe_snoc_step hpEq hpLtCap hmA
            intro hsDone; dsimp only [Arg.val] at hsDone
            rw [ffp_bv64_ofNat_toNat (by omega)] at hsDone
            have hsEq : sBv.toNat = nSegs := by omega
            have hnSegsPos : 0 < nSegs := by
              dsimp only [nSegs, ffpLoopSegCount]; rcases hduC with rfl | rfl <;> simp <;> omega
            apply ffp_wp_add_vi
            have hk1 : (kBv + 1).toNat = kBv.toNat + 1 := by
              rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega)]
            refine hJk _ ms (by dsimp only [KRank, vals, Arg.val]; omega)
              ⟨by dsimp only [vals, Arg.val]; omega,
               by dsimp only [vals, Arg.val]; rw [hk1, hpEq, hsEq, Nat.add_mul, Nat.one_mul],
               fun hCub k' hk' => ?_, ?_⟩
            · dsimp only [vals, Arg.val] at hk'
              by_cases hlt : k' < kBv.toNat
              · exact hCubPrevK hCub k' hlt
              have heq : k' = kBv.toNat := by omega
              subst heq; exact hCubPrevS hCub (by omega)
            dsimp only [vals, Arg.val]; dsimp only [nSegs] at hsEq
            rw [hk1, ffpLoftPatchesUpTo_succ_k, ← hsEq]; exact hms
          intro Jsf hJsf
          exact ffp_wp_span_seam_flags hm64 hmode64 hkLt (hJsf _ ml ⟨rfl, rfl⟩)
        intro hkDone; dsimp only [Arg.val] at hkDone
        have hkEq : kBv.toNat = mSt - 1 := by
          rw [BitVec.toNat_add, h1N, Nat.mod_eq_of_lt (by omega),
            ffp_bv64_ofNat_toNat hm64] at hkDone; omega
        have hPipeValid : FfpPipeValid frames profile du curvDen mode :=
          ⟨hmLo, hmHi, hduC, hmodeOk, hcdLo, hcdHi, hnLo, hnHi, hMod3,
           hAllFr, hAllPr, hNoFb, fun hCub k' hk' => hCubPrevK hCub k' (by omega)⟩
        have hLenPs : (ffpPipePatches frames profile du mode).length = pidBv.toNat := by
          have : pidBv.toNat = (mSt - 1) * nSegs := by rw [hpidEq, hkEq]
          dsimp only [nSegs, mSt, nPts] at this; unfold ffpPipePatches
          rw [← ffpLoftPatchesUpTo_full, ffpLoftPatchesUpTo_len, this]; omega
        rw [hkEq, ffpLoftPatchesUpTo_full] at hml
        obtain ⟨hokC, hmFin⟩ := ffp_patchBufAt_store_count (cnt1 := pidBv.toNat) (by omega)
          (by fperm hml : (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ _) ml)
        have hPidEq : BitVec.ofNat 64 pidBv.toNat = pidBv := by simp
        rw [hPidEq] at hmFin
        apply ffp_wp_add_vi; apply ffp_wp_store64_at rfl rfl hokC
        exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hPipeValid, hCapOk⟩, fun _ => rfl⟩
          (fun _ => by dsimp only; rw [hLenPs]; unfold ffpPipePatches; fperm hmFin)
          (fun h => absurd rfl h)
      intro Jdv hJdv
      exact ffp_wp_mode_dv hmode64 (hJdv _ m ⟨rfl, rfl⟩)
    intro Jns hJns
    exact ffp_wp_loop_nsegs hdu64 hn64
      (fun ⟨h3, hMod⟩ => hFail6 (fun ⟨hv, _⟩ => hMod (hv.2.2.2.2.2.2.2.2.1 h3)))
      (fun hMod => hJns _ m ⟨rfl, hMod, rfl⟩)
  intro Jdu hJdu
  exact ffp_wp_check_du13 hdu64
    (fun ⟨h1, h3⟩ => hFail6 (fun ⟨hv, _⟩ => hv.2.2.1.elim h1 h3))
    (fun hc => hJdu () m ⟨rfl, hc⟩)

/-! ## 3. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepFreeformProdUnit`) -/

@[expose] public def brepFreeformProdEnv : Env :=
  Env.ofTable brepFreeformProdSpecs

public theorem brepFreeformProdSegCert :
    SegCert [] brepFreeformProd_fns brepFreeformProdSpecs := by
  intro Γ _ hOwn
  have hCmp : Γ.Has "brep_ffp_cmp_mul_u64" brepFfpCmpMulU64Spec :=
    hOwn.has (e := ⟨"brep_ffp_cmp_mul_u64", [i64, i64, i64, i64], [i64],
      brepFfpCmpMulU64Spec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  have hLe : Γ.Has "brep_ffp_le_mul_iu" brepFfpLeMulIuSpec :=
    hOwn.has (e := ⟨"brep_ffp_le_mul_iu", [i64, i64, i64, i64], [i64],
      brepFfpLeMulIuSpec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  have hFloor : Γ.Has "brep_ffp_floor_div" brepFfpFloorDivSpec :=
    hOwn.has (e := ⟨"brep_ffp_floor_div", [i64, i64], [i64],
      brepFfpFloorDivSpec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  have hCeil : Γ.Has "brep_ffp_ceil_div" brepFfpCeilDivSpec :=
    hOwn.has (e := ⟨"brep_ffp_ceil_div", [i64, i64], [i64],
      brepFfpCeilDivSpec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  have hBern : Γ.Has "brep_ffp_bernstein_scaled" brepFfpBernsteinScaledSpec :=
    hOwn.has (e := ⟨"brep_ffp_bernstein_scaled", [i64, i64, i64, i64], [i64],
      brepFfpBernsteinScaledSpec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  have hFrame : Γ.Has "brep_ffp_check_frame" brepFfpCheckFrameSpec :=
    hOwn.has (e := ⟨"brep_ffp_check_frame", [i64], [i64],
      brepFfpCheckFrameSpec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  have hInit : Γ.Has "brep_ffp_init_patch_meta" brepFfpInitPatchMetaSpec :=
    hOwn.has (e := ⟨"brep_ffp_init_patch_meta", [i64, i64, i64, i64, i64], [i64],
      brepFfpInitPatchMetaSpec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  have hAabb : Γ.Has "brep_ffp_compute_patch_aabb" brepFfpComputePatchAabbSpec :=
    hOwn.has (e := ⟨"brep_ffp_compute_patch_aabb", [i64], [i64],
      brepFfpComputePatchAabbSpec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  have hLoftCol : Γ.Has "brep_ffp_write_loft_col" brepFfpWriteLoftColSpec :=
    hOwn.has (e := ⟨"brep_ffp_write_loft_col", [i64, i64, i64, i64, i64], [i64],
      brepFfpWriteLoftColSpec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  have hPipeCol : Γ.Has "brep_ffp_write_pipe_col" brepFfpWritePipeColSpec :=
    hOwn.has (e := ⟨"brep_ffp_write_pipe_col", [i64, i64, i64, i64, i64], [i64],
      brepFfpWritePipeColSpec, false⟩) (by simp [brepFreeformProdSpecs]) (by xfree)
  simp only [TableImpl, brepFreeformProd_fns, brepFreeformProdSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_ffp_cmp_mul_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_le_mul_iu_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_floor_div_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_ceil_div_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_bernstein_scaled_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_check_frame_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_init_patch_meta_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_compute_patch_aabb_wp Γ hFloor hCeil⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_write_loft_col_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_write_pipe_col_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_extrude_bezier2d_wp Γ hFrame hInit hAabb⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_loft_ruled_and_cubic_wp Γ hInit hLoftCol hAabb⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_pipe_sweep_frames_wp Γ hCmp hFrame hInit hPipeCol hAabb⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_ffp_eval_bezier_surf_box_wp Γ hLe hFloor hCeil hBern⟩,
    trivial⟩

public theorem brepFreeformProdMod_checkAcyclic : brepFreeformProdMod.checkAcyclic = true := by
  decide +kernel

public theorem brepFreeformProd_allFns_wf : AllFns Fn.Wf brepFreeformProdMod.fns := by
  simp only [AllFns, brepFreeformProdMod, brepFreeformProd_fns]
  exact ⟨brep_ffp_cmp_mul_u64_wf, brep_ffp_le_mul_iu_wf, brep_ffp_floor_div_wf,
    brep_ffp_ceil_div_wf, brep_ffp_bernstein_scaled_wf, brep_ffp_check_frame_wf,
    brep_ffp_init_patch_meta_wf, brep_ffp_compute_patch_aabb_wf,
    brep_ffp_write_loft_col_wf, brep_ffp_write_pipe_col_wf,
    brep_ffp_extrude_bezier2d_wf, brep_ffp_loft_ruled_and_cubic_wf,
    brep_ffp_pipe_sweep_frames_wf, brep_ffp_eval_bezier_surf_box_wf, trivial⟩

public theorem brepFreeformProdSpecs_sigs :
    brepFreeformProdSpecs.map SpecEntry.sig = brepFreeformProdMod.fns.map Fn.sig := rfl

public theorem brepFreeformProdMod_ok :
    ModuleOk brepFreeformProdEnv brepFreeformProdMod :=
  ModuleOk.ofCanonicalSigs brepFreeformProdMod_checkAcyclic brepFreeformProd_allFns_wf
    brepFreeformProdSpecs_sigs fun Γ hSat => brepFreeformProdSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepFreeformProdUnit : QbeUnit :=
  ⟨brepFreeformProdMod, brepFreeformProdEnv, brepFreeformProdMod_ok⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards (100% of Public Declarations) -/

#assert_std3 brep_ffp_pipe_sweep_frames_wp
#assert_std3 brepFreeformProdEnv
#assert_std3 brepFreeformProdSegCert
#assert_std3 brepFreeformProdMod_checkAcyclic
#assert_std3 brepFreeformProd_allFns_wf
#assert_std3 brepFreeformProdSpecs_sigs
#assert_std3 brepFreeformProdMod_ok
#assert_std3 brepFreeformProdUnit

end LeanQbe.T.Examples.BRep.Proofs
