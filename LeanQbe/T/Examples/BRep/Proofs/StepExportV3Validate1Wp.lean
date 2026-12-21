/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExportV3
public import LeanQbe.T.Examples.BRep.Ref.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Math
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Validator WP Proofs — Part 1 (`StepExportV3Validate1Wp.lean`)

Verifies functions `15`–`16` (`check_ax2`, `validate_bspline`) and provides reusable validator
combinators for `StepExportV3Validate2Wp.lean` (`<= std3`, `0 sorry`, `100%` `#assert_std3`,
FrameCalc V2.10 `framecalc.check true`, `framecalc.foldPk true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Call Combinators & Signed/Unsigned Arithmetic Helpers -/

/-- Opaque wrapper hiding a postcondition from `fsteps_nogrp` auto-application. -/
public structure StepV3HoldQ (P : Prop) : Prop where
  val : P

public theorem stepV3_wp_call_check_ax2 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aFr : Arg Val i64} {frPtr : BitVec 64} {fr : StepV3FrameModel} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_check_ax2" brepStepV3CheckAx2Spec)
    (hFrAt : StepV3FrameAt frPtr fr m) (hFr : aFr.val = frPtr := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 0#64) → (rc = 1#64 → StepV3FrameValid fr) →
      (rc = 0#64 → ¬ StepV3FrameValid fr) → wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_stepv3_check_ax2" (aFr, PUnit.unit) k) m := by
  refine ⟨fun (rc, _) m' => m' = m ∧ (rc = 1#64 ∨ rc = 0#64) ∧
      (rc = 1#64 → StepV3FrameValid fr) ∧ (rc = 0#64 → ¬ StepV3FrameValid fr), X, ?_,
    fun (rc, _) _ ⟨hm', hD, hO, hF⟩ => hm' ▸ hk rc hD hO hF, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3CheckAx2Spec, vals]; rw [hFr]
  exact ⟨fr, hFrAt, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

public theorem stepV3_wp_call_validate_bspline {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aIsPc aIdx : Arg Val i64} {descPtr isPcBv idxBv : BitVec 64}
    {sc : StepV3SceneModel} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_validate_bspline" brepStepV3ValidateBSplineSpec)
    (hCnts : StepV3CountsValid sc)
    (hIdx : if isPcBv.toNat = 0 then idxBv.toNat < sc.edges.length
            else idxBv.toNat < sc.pcurves.length)
    (hm : (StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hPc : aIsPc.val = isPcBv := by rfl)
    (hI : aIdx.val = idxBv := by rfl)
    (hk : ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      let P : Prop :=
        if isPcBv.toNat = 0 then
          let ed := sc.edges.getD idxBv.toNat default
          StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
            (ed.curveKind == stepV3CurveRatBSpline)
            ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt
        else
          let pc := sc.pcurves.getD idxBv.toNat default
          StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
            pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt
      (rc = 1#64 → P) → (rc = 6#64 → ¬ P) → wp Γ Q X (k (rc, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv3_validate_bspline" (aDesc, aIsPc, aIdx, PUnit.unit) k) m := by
  let P : Prop :=
    if isPcBv.toNat = 0 then
      let ed := sc.edges.getD idxBv.toNat default
      StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
        (ed.curveKind == stepV3CurveRatBSpline)
        ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt
    else
      let pc := sc.pcurves.getD idxBv.toNat default
      StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
        pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt
  refine ⟨fun (rc, _) m' => m' = m ∧ (rc = 1#64 ∨ rc = 6#64) ∧ (rc = 1#64 → P) ∧
      (rc = 6#64 → ¬ P), X, ?_,
    fun (rc, _) _ ⟨hm', hD, hO, hF⟩ => hm' ▸ hk rc hD hO hF, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3ValidateBSplineSpec, vals]; rw [hDesc, hPc, hI]
  exact ⟨sc, R, hCnts, hIdx, hm, fun rc hD hO hF => ⟨rfl, hD, hO, hF⟩⟩

public theorem stepV3_bv64_ne_zero_pos {x : Nat} (hx : x < 2 ^ 64)
    (hne : BitVec.ofNat 64 x ≠ 0#64) : 0 < x :=
  Classical.byContradiction fun h0 => by
    apply hne; apply BitVec.eq_of_toNat_eq
    rw [stepV3_bv64_ofNat_toNat hx]; change x = 0; omega

public theorem stepV3_bv64_not_gt_maxCount {x : Nat} (hx : x < 2 ^ 64)
    (hng : ¬ (0x03FFFFFF : BitVec 64).toNat < x % 2 ^ 64) : x ≤ stepV3MaxCount := by
  rw [Nat.mod_eq_of_lt hx] at hng
  have hm : (0x03FFFFFF : BitVec 64).toNat = stepV3MaxCount := rfl; omega

public theorem stepV3_bv64_ofInt_slt_true {a b : Int}
    (ha : stepV3InI64 a) (hb : stepV3InI64 b)
    (h : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true) : a < b := by
  rwa [BitVec.slt_iff_toInt_lt, stepV3_bv64_ofInt_toInt ha, stepV3_bv64_ofInt_toInt hb] at h

public theorem stepV3_bv64_ofInt_slt_false {a b : Int}
    (ha : stepV3InI64 a) (hb : stepV3InI64 b)
    (h : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false) : b ≤ a := by
  have hnt : ¬ (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true := by rw [h]; decide
  rw [BitVec.slt_iff_toInt_lt, stepV3_bv64_ofInt_toInt ha, stepV3_bv64_ofInt_toInt hb] at hnt
  omega

public theorem stepV3_bv64_ofInt_eq_zero {a : Int} (ha : stepV3InI64 a)
    (h : BitVec.ofInt 64 a = 0#64) : a = 0 := by
  have hi := congrArg BitVec.toInt h
  rw [stepV3_bv64_ofInt_toInt ha] at hi; exact hi

public theorem stepV3_ptr_add_assoc (p a b : BitVec 64) : (p + a) + b = p + (a + b) :=
  BitVec.add_assoc p a b

private theorem stepV3_int_mul_bound {a b : Int}
    (ha : -stepV3DirMax ≤ a ∧ a ≤ stepV3DirMax) (hb : -stepV3DirMax ≤ b ∧ b ≤ stepV3DirMax) :
    -(1152921504606846976 : Int) ≤ a * b ∧ a * b ≤ 1152921504606846976 := by
  have hM : stepV3DirMax = 1073741824 := rfl
  rw [hM] at ha hb
  have haNat : a.natAbs ≤ 1073741824 := by omega
  have hbNat : b.natAbs ≤ 1073741824 := by omega
  have hProd : (a * b).natAbs ≤ 1152921504606846976 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul haNat hbNat) (by decide)
  omega

private theorem stepV3_bv64_cross_eq_zero_iff {a b c d : Int}
    (ha : -stepV3DirMax ≤ a ∧ a ≤ stepV3DirMax) (hb : -stepV3DirMax ≤ b ∧ b ≤ stepV3DirMax)
    (hc : -stepV3DirMax ≤ c ∧ c ≤ stepV3DirMax) (hd : -stepV3DirMax ≤ d ∧ d ≤ stepV3DirMax) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b - BitVec.ofInt 64 c * BitVec.ofInt 64 d = 0#64 ↔
      a * b - c * d = 0 := by
  have hab := stepV3_int_mul_bound ha hb
  have hcd := stepV3_int_mul_bound hc hd
  have hIn : stepV3InI64 (a * b - c * d) := by unfold stepV3InI64; omega
  have hEq : BitVec.ofInt 64 a * BitVec.ofInt 64 b - BitVec.ofInt 64 c * BitVec.ofInt 64 d =
      BitVec.ofInt 64 (a * b - c * d) := by
    rw [← BitVec.ofInt_mul, ← BitVec.ofInt_mul, BitVec.sub_eq_add_neg,
      ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← Int.sub_eq_add_neg]
  rw [hEq]
  constructor
  · intro h; have hi := congrArg BitVec.toInt h
    rw [stepV3_bv64_ofInt_toInt hIn] at hi; exact hi
  · intro h; rw [h]; rfl

private theorem stepV3_lo_inI64 : stepV3InI64 (-stepV3DirMax) := by
  unfold stepV3InI64 stepV3DirMax; omega

private theorem stepV3_hi_inI64 : stepV3InI64 stepV3DirMax := by
  unfold stepV3InI64 stepV3DirMax; omega

private theorem stepV3_lo_eq : (18446744072635809792 : BitVec 64) =
    BitVec.ofInt 64 (-stepV3DirMax) := by
  apply BitVec.eq_of_toInt_eq
  rw [stepV3_bv64_ofInt_toInt stepV3_lo_inI64]; decide

private theorem stepV3_hi_eq : (1073741824 : BitVec 64) = BitVec.ofInt 64 stepV3DirMax := rfl

private theorem stepV3_lo_sub_eq : (0 : BitVec 64) - (1073741824 : BitVec 64) =
    (18446744072635809792 : BitVec 64) := rfl

private theorem stepV3_slt_lo_false_le {x : Int} (hx : stepV3InI64 x)
    (h : (BitVec.ofInt 64 x).slt (0 - 1073741824) = false) : -stepV3DirMax ≤ x :=
  stepV3_bv64_ofInt_slt_false hx stepV3_lo_inI64 (by rwa [← stepV3_lo_eq, ← stepV3_lo_sub_eq])

private theorem stepV3_slt_hi_false_le {x : Int} (hx : stepV3InI64 x)
    (h : (1073741824 : BitVec 64).slt (BitVec.ofInt 64 x) = false) : x ≤ stepV3DirMax :=
  stepV3_bv64_ofInt_slt_false stepV3_hi_inI64 hx (by rwa [← stepV3_hi_eq])

private theorem stepV3_slt_lo_true_lt {x : Int} (hx : stepV3InI64 x)
    (h : (BitVec.ofInt 64 x).slt (0 - 1073741824) = true) : x < -stepV3DirMax :=
  stepV3_bv64_ofInt_slt_true hx stepV3_lo_inI64 (by rwa [← stepV3_lo_eq, ← stepV3_lo_sub_eq])

private theorem stepV3_slt_hi_true_lt {x : Int} (hx : stepV3InI64 x)
    (h : (1073741824 : BitVec 64).slt (BitVec.ofInt 64 x) = true) : stepV3DirMax < x :=
  stepV3_bv64_ofInt_slt_true stepV3_hi_inI64 hx (by rwa [← stepV3_hi_eq])

/-! ## 2. Function `15`: `brep_stepv3_check_ax2_wp` -/

public theorem brep_stepv3_check_ax2_wp (Γ : Env) :
    ∀ xs m Q X, brepStepV3CheckAx2Spec xs m Q X →
      Func.wp Γ brep_stepv3_check_ax2.body xs m Q X := by
  dsimp [brep_stepv3_check_ax2]
  rintro ⟨frPtr, ⟨⟩⟩ m Q X ⟨fr, hFr, hQ⟩
  rcases hFr with ⟨_, ⟨haxX, haxY, haxZ, laxX, laxY, laxZ⟩,
    ⟨hrfX, hrfY, hrfZ, lrfX, lrfY, lrfZ⟩⟩
  rw [stepV3_ptr_add_assoc] at laxY laxZ lrfY lrfZ
  dsimp only [Func.wp, brep_stepv3_check_ax2_body]
  have hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 0#64) →
      (rc = 1#64 → StepV3FrameValid fr) → (rc = 0#64 → ¬ StepV3FrameValid fr) →
      Q (rc, PUnit.unit) m) := ⟨hQ⟩
  clear hQ
  sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 laxX; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 laxY; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 laxZ; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lrfX; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lrfY; sym => fsteps_nogrp; ftactic =>
  apply stepV3_wp_load64 lrfZ
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_lo_true_lt haxX (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_hi_true_lt haxX (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_lo_true_lt haxY (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_hi_true_lt haxY (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_lo_true_lt haxZ (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_hi_true_lt haxZ (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_lo_true_lt hrfX (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_hi_true_lt hrfX (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_lo_true_lt hrfY (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_hi_true_lt hrfY (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_lo_true_lt hrfZ (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV; have := stepV3_slt_hi_true_lt hrfZ (by assumption)
        unfold StepV3FrameValid at hV; omega
    · ftactic =>
        apply hHold.val 0#64 (Or.inr rfl) (fun h => absurd h (by decide))
        intro _ hV
        have haxXl := stepV3_slt_lo_false_le haxX (by assumption)
        have haxXh := stepV3_slt_hi_false_le haxX (by assumption)
        have haxYl := stepV3_slt_lo_false_le haxY (by assumption)
        have haxYh := stepV3_slt_hi_false_le haxY (by assumption)
        have haxZl := stepV3_slt_lo_false_le haxZ (by assumption)
        have haxZh := stepV3_slt_hi_false_le haxZ (by assumption)
        have hrfXl := stepV3_slt_lo_false_le hrfX (by assumption)
        have hrfXh := stepV3_slt_hi_false_le hrfX (by assumption)
        have hrfYl := stepV3_slt_lo_false_le hrfY (by assumption)
        have hrfYh := stepV3_slt_hi_false_le hrfY (by assumption)
        have hrfZl := stepV3_slt_lo_false_le hrfZ (by assumption)
        have hrfZh := stepV3_slt_hi_false_le hrfZ (by assumption)
        have hcx0 := (stepV3_bv64_cross_eq_zero_iff ⟨haxYl, haxYh⟩ ⟨hrfZl, hrfZh⟩
          ⟨haxZl, haxZh⟩ ⟨hrfYl, hrfYh⟩).mp (by assumption)
        have hcy0 := (stepV3_bv64_cross_eq_zero_iff ⟨haxZl, haxZh⟩ ⟨hrfXl, hrfXh⟩
          ⟨haxXl, haxXh⟩ ⟨hrfZl, hrfZh⟩).mp (by assumption)
        have hcz0 := (stepV3_bv64_cross_eq_zero_iff ⟨haxXl, haxXh⟩ ⟨hrfYl, hrfYh⟩
          ⟨haxYl, haxYh⟩ ⟨hrfXl, hrfXh⟩).mp (by assumption)
        rcases hV.2.2.2.2.2.2.2.2.2.2.2.2 with h1 | h2 | h3
        · exact h1 hcx0
        · exact h2 hcy0
        · exact h3 hcz0
    all_goals ftactic =>
      apply hHold.val 1#64 (Or.inl rfl) _ (fun h => absurd h (by decide))
      intro _
      have haxXl := stepV3_slt_lo_false_le haxX (by assumption)
      have haxXh := stepV3_slt_hi_false_le haxX (by assumption)
      have haxYl := stepV3_slt_lo_false_le haxY (by assumption)
      have haxYh := stepV3_slt_hi_false_le haxY (by assumption)
      have haxZl := stepV3_slt_lo_false_le haxZ (by assumption)
      have haxZh := stepV3_slt_hi_false_le haxZ (by assumption)
      have hrfXl := stepV3_slt_lo_false_le hrfX (by assumption)
      have hrfXh := stepV3_slt_hi_false_le hrfX (by assumption)
      have hrfYl := stepV3_slt_lo_false_le hrfY (by assumption)
      have hrfYh := stepV3_slt_hi_false_le hrfY (by assumption)
      have hrfZl := stepV3_slt_lo_false_le hrfZ (by assumption)
      have hrfZh := stepV3_slt_hi_false_le hrfZ (by assumption)
      refine ⟨haxXl, haxXh, haxYl, haxYh, haxZl, haxZh,
        hrfXl, hrfXh, hrfYl, hrfYh, hrfZl, hrfZh, ?_⟩
      by_cases hcx : fr.ax.yS * fr.ref.zS - fr.ax.zS * fr.ref.yS = 0
      · by_cases hcy : fr.ax.zS * fr.ref.xS - fr.ax.xS * fr.ref.zS = 0
        · by_cases hcz : fr.ax.xS * fr.ref.yS - fr.ax.yS * fr.ref.xS = 0
          · exfalso
            have h1 := (stepV3_bv64_cross_eq_zero_iff ⟨haxYl, haxYh⟩ ⟨hrfZl, hrfZh⟩
              ⟨haxZl, haxZh⟩ ⟨hrfYl, hrfYh⟩).mpr hcx
            have h2 := (stepV3_bv64_cross_eq_zero_iff ⟨haxZl, haxZh⟩ ⟨hrfXl, hrfXh⟩
              ⟨haxXl, haxXh⟩ ⟨hrfZl, hrfZh⟩).mpr hcy
            have h3 := (stepV3_bv64_cross_eq_zero_iff ⟨haxXl, haxXh⟩ ⟨hrfYl, hrfYh⟩
              ⟨haxYl, haxYh⟩ ⟨hrfXl, hrfXh⟩).mpr hcz
            first
            | exact (by assumption : _ ≠ (0 : BitVec 64)) h1
            | exact (by assumption : _ ≠ (0 : BitVec 64)) h2
            | exact (by assumption : _ ≠ (0 : BitVec 64)) h3
          · exact Or.inr (Or.inr hcz)
        · exact Or.inr (Or.inl hcy)
      · exact Or.inl hcx

private theorem stepV3_bv64_ofInt_sle_true {a b : Int}
    (ha : stepV3InI64 a) (hb : stepV3InI64 b)
    (h : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true) : a ≤ b := by
  rwa [BitVec.sle_iff_toInt_le, stepV3_bv64_ofInt_toInt ha, stepV3_bv64_ofInt_toInt hb] at h

private theorem stepV3_bv64_ofInt_sle_false {a b : Int}
    (ha : stepV3InI64 a) (hb : stepV3InI64 b)
    (h : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false) : b < a := by
  have hnt : ¬ (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true := by rw [h]; decide
  rw [BitVec.sle_iff_toInt_le, stepV3_bv64_ofInt_toInt ha, stepV3_bv64_ofInt_toInt hb] at hnt
  omega

private theorem stepV3_scene_bspline_fields {descPtr : BitVec 64} {sc : StepV3SceneModel}
    {m : Mem 64} (hLive : StepV3SceneLiveAt descPtr sc m) :
    ∃ cP kP pcP eP : BitVec 64,
      loadVal m i64 (descPtr + 16#64) = some cP ∧
      loadVal m i64 (descPtr + 24#64) = some (BitVec.ofNat 64 sc.ctrlPts.length) ∧
      loadVal m i64 (descPtr + 32#64) = some kP ∧
      loadVal m i64 (descPtr + 40#64) = some (BitVec.ofNat 64 sc.knots.length) ∧
      loadVal m i64 (descPtr + 56#64) = some (BitVec.ofNat 64 sc.pcurvePts.length) ∧
      loadVal m i64 (descPtr + 64#64) = some pcP ∧
      loadVal m i64 (descPtr + 80#64) = some eP ∧
      StepV3EdgeArrayAt eP sc.edges m ∧
      (0 < sc.knots.length → StepV3KnotArrayAt kP sc.knots m) ∧
      (0 < sc.ctrlPts.length → StepV3CtrlPtArrayAt cP sc.ctrlPts m) ∧
      (0 < sc.pcurves.length → StepV3PcurveArrayAt pcP sc.pcurves m) := by
  rcases hLive with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, cP, kP, _, pcP, eP, _, _, _, _, _,
    _, _, lcP, lnc, lkP, lnk, _, lnp2, lpcP, _, leP, _,
    _, _, _, _, _, _, _, _, _, _, _,
    _, hCa, hKa, _, hPca, hEa, _, _, _, _, _⟩,
    ⟨_, cP', kP', _, pcP', eP', _, _, _, _, _,
    _, _, lc', hcNe, lk', hkNe, _, _, lpc', hpcNe, le', heNe,
    _, _, _, _, _, _, _, _, _, _⟩⟩
  have heEq : eP = eP' := Option.some.inj (leP.symm.trans le')
  have hpcEq : pcP = pcP' := Option.some.inj (lpcP.symm.trans lpc')
  have hkEq : kP = kP' := Option.some.inj (lkP.symm.trans lk')
  have hcEq : cP = cP' := Option.some.inj (lcP.symm.trans lc')
  exact ⟨cP, kP, pcP, eP, lcP, lnc, lkP, lnk, lnp2, lpcP, leP,
    hEa (heEq ▸ heNe), fun h => hKa (hkEq ▸ hkNe h),
    fun h => hCa (hcEq ▸ hcNe h), fun h => hPca (hpcEq ▸ hpcNe h)⟩

private theorem stepV3_bv64_succ_toNat {k n : BitVec 64} (hk : k.toNat < n.toNat) :
    (k + 1).toNat = k.toNat + 1 :=
  stepV3_bv64_add_toNat (by have := n.isLt; change k.toNat + 1 < 2 ^ 64; omega)

private theorem stepV3_knot_at_bv {kP kstBv j : BitVec 64} {ks : List StepV3KnotModel}
    {m : Mem 64} {kst : Nat} (hKst : kstBv.toNat = kst) (hKa : StepV3KnotArrayAt kP ks m)
    (hIdx : kst + j.toNat < ks.length) :
    let kn := ks.getD (kst + j.toNat) default
    stepV3InI64 kn.uS ∧ kn.mult < 2 ^ 64 ∧
    loadVal m i64 (kP + (kstBv + j) * 16#64) = some (BitVec.ofInt 64 kn.uS) ∧
    loadVal m i64 (kP + (kstBv + j) * 16#64 + 8#64) = some (BitVec.ofNat 64 kn.mult) := by
  have hAdd : (kstBv + j).toNat = kst + j.toNat := by
    rw [stepV3_bv64_add_toNat (by have := hKa.1; omega)]; omega
  rcases hKa.2 (kst + j.toNat) hIdx with ⟨hu, hm, lu, lm⟩
  have hA : kP + BitVec.ofNat 64 (16 * (kst + j.toNat)) = kP + (kstBv + j) * 16#64 := by
    rw [← hAdd, ← stepV3_bv64_mul_eq kP (kstBv + j) 16]
  rw [hA] at lu lm
  rw [stepV3GetD_eq_getElem ks _ hIdx]
  exact ⟨hu, hm, lu, lm⟩

private theorem stepV3_knot_prev_bv {kP kstBv j : BitVec 64} {ks : List StepV3KnotModel}
    {m : Mem 64} {kst : Nat} (hKst : kstBv.toNat = kst) (hKa : StepV3KnotArrayAt kP ks m)
    (hPos : 0 < j.toNat) (hIdx : kst + j.toNat - 1 < ks.length) :
    let kn := ks.getD (kst + (j.toNat - 1)) default
    stepV3InI64 kn.uS ∧
    loadVal m i64 (kP + (kstBv + j - 1) * 16#64) = some (BitVec.ofInt 64 kn.uS) := by
  have hAdd : (kstBv + j).toNat = kst + j.toNat := by
    rw [stepV3_bv64_add_toNat (by have := hKa.1; omega)]; omega
  have hPrev : (kstBv + j - 1).toNat = kst + j.toNat - 1 := by
    rw [stepV3_bv64_sub_toNat (by rw [hAdd]; change 1 ≤ _; omega), hAdd]
    change kst + j.toNat - 1 = _; rfl
  rcases hKa.2 (kst + j.toNat - 1) hIdx with ⟨hu, _, lu, _⟩
  have hA : kP + BitVec.ofNat 64 (16 * (kst + j.toNat - 1)) = kP + (kstBv + j - 1) * 16#64 := by
    rw [← hPrev, ← stepV3_bv64_mul_eq kP (kstBv + j - 1) 16]
  rw [hA] at lu
  have hEq : kst + (j.toNat - 1) = kst + j.toNat - 1 := by omega
  rw [hEq, stepV3GetD_eq_getElem ks _ hIdx]
  exact ⟨hu, lu⟩

private theorem stepV3_ctrl_w_bv {cP cstBv k : BitVec 64} {cs : List StepV3CtrlPtModel}
    {m : Mem 64} {cst : Nat} (hCst : cstBv.toNat = cst) (hCa : StepV3CtrlPtArrayAt cP cs m)
    (hIdx : cst + k.toNat < cs.length) :
    let cp := cs.getD (cst + k.toNat) default
    cp.wS < 2 ^ 64 ∧
    loadVal m i64 (cP + (cstBv + k) * 32#64 + 24#64) = some (BitVec.ofNat 64 cp.wS) := by
  have hAdd : (cstBv + k).toNat = cst + k.toNat := by
    rw [stepV3_bv64_add_toNat (by have := hCa.1; omega)]; omega
  rcases hCa.2 (cst + k.toNat) hIdx with ⟨hw, _, lw⟩
  have hA : cP + BitVec.ofNat 64 (32 * (cst + k.toNat)) = cP + (cstBv + k) * 32#64 := by
    rw [← hAdd, ← stepV3_bv64_mul_eq cP (cstBv + k) 32]
  rw [hA] at lw; rw [stepV3GetD_eq_getElem cs _ hIdx]; exact ⟨hw, lw⟩

private structure StepV3BspQuery where
  pool : Nat
  rat  : Bool
  deg  : Nat
  cst  : Nat
  ccnt : Nat
  kst  : Nat
  kcnt : Nat

private def stepV3BspQuery (sc : StepV3SceneModel) (isPc idx : Nat) : StepV3BspQuery :=
  if isPc = 0 then
    let ed := sc.edges.getD idx default
    ⟨sc.ctrlPts.length, ed.curveKind == stepV3CurveRatBSpline,
      ed.bsDeg, ed.bsCtrlSt, ed.bsCtrlCnt, ed.bsKnotSt, ed.bsKnotCnt⟩
  else
    let pc := sc.pcurves.getD idx default
    ⟨sc.pcurvePts.length, false, pc.deg, pc.ptStart, pc.ptCnt, pc.knotStart, pc.knotCnt⟩

private theorem stepV3BspQuery_spec_iff (sc : StepV3SceneModel) (isPc idx : Nat) :
    let q := stepV3BspQuery sc isPc idx
    StepV3BSplineParamsValid q.pool sc.knots sc.ctrlPts q.rat q.deg q.cst q.ccnt q.kst q.kcnt ↔
      (if isPc = 0 then
        let ed := sc.edges.getD idx default
        StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
          (ed.curveKind == stepV3CurveRatBSpline)
          ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt
      else
        let pc := sc.pcurves.getD idx default
        StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
          pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt) := by
  by_cases h0 : isPc = 0 <;> simp [stepV3BspQuery, h0]

/-! ## 3. Function `16`: `brep_stepv3_validate_bspline_wp` -/

public theorem brep_stepv3_validate_bspline_wp (Γ : Env) :
    ∀ xs m Q X, brepStepV3ValidateBSplineSpec xs m Q X →
      Func.wp Γ brep_stepv3_validate_bspline.body xs m Q X := by
  dsimp [brep_stepv3_validate_bspline]
  rintro ⟨descPtr, isPcBv, idxBv, ⟨⟩⟩ m Q X ⟨sc, R, hCnts, hIdx, hm, hQ⟩
  obtain ⟨cP, kP, pcP, eP, lcP, lnc, lkP, lnk, lnp2, lpcP, leP,
    hEa', hKaOf, hCaOf, hPcaOf⟩ := stepV3_scene_bspline_fields (stepV3SceneLiveAt_in_frame hm)
  have hMax : stepV3MaxCount = 0x03FFFFFF := rfl
  have hNcLe : sc.ctrlPts.length ≤ stepV3MaxCount := hCnts.2.2.2.1
  have hNkLe : sc.knots.length ≤ stepV3MaxCount := hCnts.2.2.2.2.1
  have hNp2Le : sc.pcurvePts.length ≤ stepV3MaxCount := hCnts.2.2.2.2.2.1
  clear hm R hCnts
  let q := stepV3BspQuery sc isPcBv.toNat idxBv.toNat
  have hGoalP := stepV3BspQuery_spec_iff sc isPcBv.toNat idxBv.toNat
  have hHold : StepV3HoldQ (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 → StepV3BSplineParamsValid q.pool sc.knots sc.ctrlPts q.rat
        q.deg q.cst q.ccnt q.kst q.kcnt) →
      (rc = 6#64 → ¬ StepV3BSplineParamsValid q.pool sc.knots sc.ctrlPts q.rat
        q.deg q.cst q.ccnt q.kst q.kcnt) → Q (rc, PUnit.unit) m) :=
    ⟨fun rc hD hO hF => hQ rc hD (fun h => hGoalP.mp (hO h)) (fun h hp => hF h (hGoalP.mpr hp))⟩
  clear hQ hGoalP
  dsimp only [Func.wp, brep_stepv3_validate_bspline_body]
  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64])
    (fun (degBv, cstBv, ccntBv, kstBv, kcntBv, poolBv, isRatBv, _) mJ =>
      mJ = m ∧ degBv.toNat = q.deg ∧ cstBv.toNat = q.cst ∧ ccntBv.toNat = q.ccnt ∧
      kstBv.toNat = q.kst ∧ kcntBv.toNat = q.kcnt ∧ poolBv = BitVec.ofNat 64 q.pool ∧
      (isRatBv ≠ 0#64 ↔ q.rat = true))
  · intro _ ⟨degBv, cstBv, ccntBv, kstBv, kcntBv, poolBv, isRatBv, ⟨⟩⟩ mJ
      ⟨hmJ, hDeg, hCst, hCcnt, hKst, hKcnt, hPool, hRat⟩
    cases hmJ
    have hPoolLe : q.pool ≤ stepV3MaxCount := by
      dsimp only [q, stepV3BspQuery]; split <;> assumption
    have hPoolNat : poolBv.toNat = q.pool := by rw [hPool, stepV3_bv64_ofNat_toNat (by omega)]
    have hNkNat : (BitVec.ofNat 64 sc.knots.length).toNat = sc.knots.length :=
      stepV3_bv64_ofNat_toNat (by omega)
    have h1n : (1 : BitVec 64).toNat = 1 := rfl
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have h3n : (3 : BitVec 64).toNat = 3 := rfl
    sym => fsteps_nogrp; ftactic =>
    apply stepV3_wp_load64 lnk
    sym =>
      fsteps_nogrp
      · ftactic =>
          apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
          intro _ hV; rcases hV with ⟨_, _⟩; omega
      · ftactic =>
          apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
          intro _ hV; rcases hV with ⟨_, _, _⟩; omega
      · ftactic =>
          apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
          intro _ hV; rcases hV with ⟨_, _, _, _⟩; omega
      · ftactic =>
          apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
          intro _ hV; rcases hV with ⟨_, _, _, _, _⟩; omega
      · ftactic =>
          apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
          intro _ hV; rcases hV with ⟨_, _, _, _, _⟩; omega
      · ftactic =>
          apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
          intro _ hV; rcases hV with ⟨_, _, _, _, _, _⟩; omega
      · ftactic =>
          apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
          intro _ hV; rcases hV with ⟨_, _, _, _, _, _, _⟩; omega
      · ftactic =>
          apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
          intro _ hV; rcases hV with ⟨_, _, _, _, _, _, _⟩; omega
      · ftactic =>
          have hd1 : 1 ≤ q.deg := by omega
          have hd3 : q.deg ≤ 3 := by omega
          have hDeg1 : (degBv + 1).toNat = q.deg + 1 := by
            rw [stepV3_bv64_add_toNat (by change degBv.toNat + 1 < 2 ^ 64; omega)]
            change degBv.toNat + 1 = _; omega
          have hcd : q.deg + 1 ≤ q.ccnt := by omega
          have hcp : q.cst + q.ccnt ≤ q.pool := by omega
          have hk2 : 2 ≤ q.kcnt := by omega
          have hkp : q.kst + q.kcnt ≤ sc.knots.length := by omega
          have hKa' := hKaOf (by omega)
          apply stepV3_wp_load64 lkP
          sym =>
            fsteps_nogrp
            ftactic =>
              floop_inv
                (inv := fun (sumM, j, ()) ml =>
                  ml = m ∧ j.toNat ≤ q.kcnt ∧
                  sumM.toNat = stepV3KnotMultSum sc.knots q.kst j.toNat ∧ sumM.toNat ≤ 4 * j.toNat ∧
                  (∀ i, i < j.toNat → let kn := sc.knots.getD (q.kst + i) default
                    1 ≤ kn.mult ∧
                    (if i = 0 ∨ i + 1 = q.kcnt then kn.mult ≤ q.deg + 1 else kn.mult ≤ q.deg)) ∧
                  (∀ i, i + 1 < j.toNat →
                    (sc.knots.getD (q.kst + i) default).uS <
                    (sc.knots.getD (q.kst + i + 1) default).uS))
                (μ := fun (_, j, ()) => q.kcnt - j.toNat)
              · fjump
                exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _,
                  fun i hi => by have : (0 : BitVec 64).toNat = 0 := rfl; omega,
                  fun i hi => by have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
              · rename_i ih hjLe hSumEq hSumBd hMultPrev hIncPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjLt : j.toNat < q.kcnt := by omega
                      have ⟨huI64, hm64, lKu, lKm⟩ :=
                        stepV3_knot_at_bv (j := j) hKst hKa' (by omega)
                      apply stepV3_wp_load64 lKm
                      apply wp_join_state1 (fun x : BitVec 64 => x)
                        (fun mm ml => ml = m ∧ mm.toNat =
                          if j.toNat = 0 ∨ j.toNat + 1 = q.kcnt then q.deg + 1 else q.deg)
                      · intro _ mm ml ⟨hml, hMm⟩
                        cases hml
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
                              intro _ hV; have hM := hV.2.2.2.2.2.2.1 j.toNat hjLt
                              have hlt : (BitVec.ofNat 64
                                  (sc.knots.getD (q.kst + j.toNat) default).mult).toNat <
                                  (1 : BitVec 64).toNat := by assumption
                              rw [stepV3_bv64_ofNat_toNat hm64] at hlt; omega
                          · ftactic =>
                              apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
                              intro _ hV; have hM := hV.2.2.2.2.2.2.1 j.toNat hjLt
                              have hgt : mm.toNat < (BitVec.ofNat 64
                                  (sc.knots.getD (q.kst + j.toNat) default).mult).toNat := by
                                assumption
                              rw [stepV3_bv64_ofNat_toNat hm64, hMm] at hgt
                              split at hgt <;> (split at hM <;> omega)
                          · ftactic =>
                              have hM1 : 1 ≤ (sc.knots.getD (q.kst + j.toNat) default).mult := by
                                have h1 : ¬ (BitVec.ofNat 64
                                    (sc.knots.getD (q.kst + j.toNat) default).mult).toNat <
                                    (1 : BitVec 64).toNat := by assumption
                                rw [stepV3_bv64_ofNat_toNat hm64] at h1; omega
                              have hMle : (sc.knots.getD (q.kst + j.toNat) default).mult ≤
                                  (if j.toNat = 0 ∨ j.toNat + 1 = q.kcnt then q.deg + 1
                                   else q.deg) := by
                                have h1 : ¬ mm.toNat < (BitVec.ofNat 64
                                    (sc.knots.getD (q.kst + j.toNat) default).mult).toNat := by
                                  assumption
                                rw [stepV3_bv64_ofNat_toNat hm64, hMm] at h1; omega
                              have hMle4 : (sc.knots.getD (q.kst + j.toNat) default).mult ≤ 4 := by
                                split at hMle <;> omega
                              apply wp_join_state0 (fun (_ : Unit) ml =>
                                ml = m ∧ (0 < j.toNat →
                                  (sc.knots.getD (q.kst + (j.toNat - 1)) default).uS <
                                  (sc.knots.getD (q.kst + j.toNat) default).uS))
                              · intro _ _ ml ⟨hml, hStepInc⟩
                                cases hml
                                have hj1 := stepV3_bv64_succ_toNat (n := kcntBv) (by omega)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      change q.kcnt - (j + 1).toNat < q.kcnt - j.toNat
                                      rw [hj1]; omega
                                  · ftactic =>
                                      have hSum1 : (sumM + BitVec.ofNat 64
                                          (sc.knots.getD (q.kst + j.toNat) default).mult).toNat =
                                          sumM.toNat +
                                          (sc.knots.getD (q.kst + j.toNat) default).mult := by
                                        rw [stepV3_bv64_add_toNat (by
                                          rw [stepV3_bv64_ofNat_toNat hm64]; omega),
                                          stepV3_bv64_ofNat_toNat hm64]
                                      refine ⟨rfl, by omega, ?_, by omega, ?_, ?_⟩
                                      · rw [hSum1, hj1]; unfold stepV3KnotMultSum; rw [hSumEq]
                                      · intro i hi; rw [hj1] at hi
                                        by_cases heq : i = j.toNat
                                        · subst heq
                                          exact ⟨hM1, by split <;> (split at hMle <;> omega)⟩
                                        · exact hMultPrev i (by omega)
                                      · intro i hi; rw [hj1] at hi
                                        by_cases heq : i + 1 = j.toNat
                                        · have hiEq : i = j.toNat - 1 := by omega
                                          rw [show q.kst + i + 1 = q.kst + j.toNat by omega, hiEq]
                                          exact hStepInc (by omega)
                                        · exact hIncPrev i (by omega)
                              · intro _ hJ0
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hjPos : 0 < j.toNat := by
                                        have : (0 : BitVec 64).toNat < j.toNat := by assumption
                                        have : (0 : BitVec 64).toNat = 0 := rfl; omega
                                      have ⟨huPI64, lKuP⟩ :=
                                        stepV3_knot_prev_bv hKst hKa' hjPos (by omega)
                                      apply stepV3_wp_load64 lKuP; sym => fsteps_nogrp; ftactic =>
                                      apply stepV3_wp_load64 lKu
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            apply hHold.val 6#64 (Or.inr rfl)
                                              (fun h => absurd h (by decide))
                                            intro _ hV
                                            have hInc := hV.2.2.2.2.2.2.2.1 (j.toNat - 1) (by omega)
                                            have hIdxEq : q.kst + (j.toNat - 1) + 1 =
                                                q.kst + j.toNat := by omega
                                            rw [hIdxEq] at hInc
                                            have hGe := stepV3_bv64_ofInt_sle_true huI64 huPI64
                                              (by assumption)
                                            omega
                                        · ftactic =>
                                            apply hJ0 () m
                                            exact ⟨rfl, fun _ => stepV3_bv64_ofInt_sle_false
                                              huI64 huPI64 (by assumption)⟩
                                  · ftactic =>
                                      have hj0 : j.toNat = 0 := by
                                        have : ¬ (0 : BitVec 64).toNat < j.toNat := by assumption
                                        have : (0 : BitVec 64).toNat = 0 := rfl; omega
                                      apply hJ0 () m; exact ⟨rfl, fun h => by omega⟩
                      · intro _ hJm
                        apply wp_join_state0 (fun (_ : Unit) ml =>
                          ml = m ∧ (j.toNat = 0 ∨ j.toNat + 1 = q.kcnt))
                        · intro _ _ ml ⟨hml, hBnd⟩
                          cases hml; sym => fsteps_nogrp; ftactic =>
                            exact ⟨rfl, by rw [hDeg1, ite_eq_left hBnd]⟩
                        · intro _ hJb
                          have hj1 := stepV3_bv64_succ_toNat (n := kcntBv) (by omega)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hj0 : j = 0 := by assumption
                                apply hJb () m; exact ⟨rfl, Or.inl (by rw [hj0]; rfl)⟩
                            · ftactic =>
                                have hj1Eq : j + 1 = kcntBv := by assumption
                                have h1 := congrArg BitVec.toNat hj1Eq
                                apply hJb () m; exact ⟨rfl, Or.inr (by omega)⟩
                            · ftactic =>
                                have hjNe0 : j ≠ 0 := by assumption
                                have hjNeK : j + 1 ≠ kcntBv := by assumption
                                have hNot : ¬ (j.toNat = 0 ∨ j.toNat + 1 = q.kcnt) := by
                                  rintro (h0 | h1)
                                  · exact hjNe0 (BitVec.eq_of_toNat_eq h0)
                                  · exact hjNeK (BitVec.eq_of_toNat_eq (by omega))
                                exact ⟨rfl, by rw [ite_eq_right hNot]; exact hDeg⟩
                  · ftactic =>
                      have hjEnd : j.toNat = q.kcnt := by omega
                      rw [hjEnd] at hSumEq
                      have hRhsNat : (ccntBv + degBv + 1).toNat = q.ccnt + q.deg + 1 := by
                        have h1 : (ccntBv + degBv).toNat = q.ccnt + q.deg := by
                          rw [stepV3_bv64_add_toNat (by omega)]; omega
                        rw [stepV3_bv64_add_toNat (by rw [h1]; change _ + 1 < 2 ^ 64; omega), h1]
                        rfl
                      apply hHold.val 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
                      intro _ hV; have hS := hV.2.2.2.2.2.2.2.2.1
                      have hne : sumM ≠ ccntBv + degBv + 1 := by assumption
                      apply hne; apply BitVec.eq_of_toNat_eq; rw [hSumEq, hRhsNat, hS]
                  · ftactic =>
                      have hjEnd : j.toNat = q.kcnt := by omega
                      rw [hjEnd] at hSumEq hMultPrev hIncPrev
                      have hRhsNat : (ccntBv + degBv + 1).toNat = q.ccnt + q.deg + 1 := by
                        have h1 : (ccntBv + degBv).toNat = q.ccnt + q.deg := by
                          rw [stepV3_bv64_add_toNat (by omega)]; omega
                        rw [stepV3_bv64_add_toNat (by rw [h1]; change _ + 1 < 2 ^ 64; omega), h1]
                        rfl
                      have hSumOk :
                          stepV3KnotMultSum sc.knots q.kst q.kcnt = q.ccnt + q.deg + 1 := by
                        have heq : sumM = ccntBv + degBv + 1 := by assumption
                        have h1 := congrArg BitVec.toNat heq; rw [hSumEq, hRhsNat] at h1; exact h1
                      apply wp_join_state0 (fun (_ : Unit) ml =>
                        ml = m ∧ (q.rat = true →
                          ∀ i, i < q.ccnt → 0 < (sc.ctrlPts.getD (q.cst + i) default).wS))
                      · intro _ _ ml ⟨hml, hWAll⟩
                        cases hml; sym => fsteps_nogrp; ftactic =>
                          apply hHold.val 1#64 (Or.inl rfl)
                            (fun _ => ⟨hd1, hd3, hcd, hcp, hk2, hkp,
                              hMultPrev, hIncPrev, hSumOk, hWAll⟩)
                            (fun h => absurd h (by decide))
                      · intro _ hJEnd
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hRatTrue : q.rat = true := hRat.mp (by assumption)
                              have hIsEdge : isPcBv.toNat = 0 :=
                                Classical.byContradiction fun hne => by
                                dsimp only [q, stepV3BspQuery] at hRatTrue
                                rw [ite_eq_right hne] at hRatTrue; cases hRatTrue
                              have hPoolCtrl : q.pool = sc.ctrlPts.length := by
                                dsimp only [q, stepV3BspQuery]; rw [ite_eq_left hIsEdge]
                              have hCa' := hCaOf (by omega)
                              apply stepV3_wp_load64 lcP
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  floop_inv
                                    (inv := fun (k, ()) ml => ml = m ∧ k.toNat ≤ q.ccnt ∧
                                      ∀ i, i < k.toNat →
                                        0 < (sc.ctrlPts.getD (q.cst + i) default).wS)
                                    (μ := fun (k, ()) => q.ccnt - k.toNat)
                                  · fjump
                                    exact ⟨rfl, Nat.zero_le _, fun i hi => by
                                      have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
                                  · rename_i ihK hkLe hWPrev
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hkLt : k.toNat < q.ccnt := by omega
                                          have ⟨hw64, lCw⟩ :=
                                            stepV3_ctrl_w_bv (k := k) hCst hCa' (by omega)
                                          have hk1 :=
                                            stepV3_bv64_succ_toNat (n := ccntBv) (by omega)
                                          apply stepV3_wp_load64 lCw
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                apply hHold.val 6#64 (Or.inr rfl)
                                                  (fun h => absurd h (by decide))
                                                intro _ hV
                                                have hwPos :=
                                                  hV.2.2.2.2.2.2.2.2.2 hRatTrue k.toNat hkLt
                                                have h0 : BitVec.ofNat 64
                                                    (sc.ctrlPts.getD (q.cst + k.toNat) default).wS
                                                    = 0 := by assumption
                                                have h1 := congrArg BitVec.toNat h0
                                                rw [stepV3_bv64_ofNat_toNat hw64] at h1
                                                change _ = 0 at h1; omega
                                            · ftactic =>
                                                change q.ccnt - (k + 1).toNat < q.ccnt - k.toNat
                                                rw [hk1]; omega
                                            · ftactic =>
                                                have hwPos : 0 < (sc.ctrlPts.getD
                                                    (q.cst + k.toNat) default).wS :=
                                                  stepV3_bv64_ne_zero_pos hw64 (by assumption)
                                                refine ⟨rfl, by omega, fun i hi => ?_⟩
                                                rw [hk1] at hi
                                                by_cases heq : i = k.toNat
                                                · subst heq; exact hwPos
                                                · exact hWPrev i (by omega)
                                      · ftactic =>
                                          have hkEnd : k.toNat = q.ccnt := by omega
                                          rw [hkEnd] at hWPrev; apply hJEnd () m
                                          exact ⟨rfl, fun _ => hWPrev⟩
                          · ftactic =>
                              have hRatFalse : q.rat ≠ true := fun ht =>
                                absurd (by assumption : isRatBv = 0#64) (hRat.mpr ht)
                              apply hJEnd () m; exact ⟨rfl, fun ht => absurd ht hRatFalse⟩
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hIs0 : isPcBv = 0 := by assumption
          have hIs0n : isPcBv.toNat = 0 := by rw [hIs0]; rfl
          have hIdxLt : idxBv.toNat < sc.edges.length := by simpa [hIs0n] using hIdx
          have hEd := hEa'.2 idxBv.toNat hIdxLt
          rw [← stepV3_bv64_mul_eq eP idxBv 144] at hEd
          rcases hEd with ⟨_, hCk32, _, _, _, _, hDeg32, hCst32, hCcnt32, hKst32, hKcnt32,
            _, _, _, _, _, lCk, _, _, _, _, lDeg, lCst, lCcnt, lKst, lKcnt, _, _, _, _, _⟩
          have hGetE : sc.edges.getD idxBv.toNat default = sc.edges[idxBv.toNat]'hIdxLt :=
            stepV3GetD_eq_getElem sc.edges _ hIdxLt
          apply stepV3_wp_load64 leP; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lDeg; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lCst; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lCcnt; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lKst; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lKcnt; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load64 lnc; sym => fsteps_nogrp; ftactic =>
          apply wp_join_state1 (fun x : BitVec 64 => x)
            (fun rBv ml => ml = m ∧ (rBv ≠ 0#64 ↔ q.rat = true))
          · intro _ rBv ml ⟨hml, hRatOk⟩
            cases hml; sym => fsteps_nogrp; ftactic =>
              refine ⟨rfl,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_left hIs0n, hGetE]
                   exact stepV3_bv32_zext64_toNat _ hDeg32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_left hIs0n, hGetE]
                   exact stepV3_bv32_zext64_toNat _ hCst32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_left hIs0n, hGetE]
                   exact stepV3_bv32_zext64_toNat _ hCcnt32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_left hIs0n, hGetE]
                   exact stepV3_bv32_zext64_toNat _ hKst32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_left hIs0n, hGetE]
                   exact stepV3_bv32_zext64_toNat _ hKcnt32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_left hIs0n], hRatOk⟩
          · intro _ hJr
            sym => fsteps_nogrp; ftactic =>
            apply stepV3_wp_load32 lCk
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hCkEq : BitVec.zeroExtend 64
                      (BitVec.ofNat 32 (sc.edges[idxBv.toNat]'hIdxLt).curveKind) = 5 := by
                    assumption
                  have hCk5 : (sc.edges[idxBv.toNat]'hIdxLt).curveKind = stepV3CurveRatBSpline := by
                    have h1 := congrArg BitVec.toNat hCkEq
                    rw [stepV3_bv32_zext64_toNat _ hCk32] at h1; exact h1
                  refine ⟨rfl, ?_⟩; dsimp only [q, stepV3BspQuery]
                  rw [ite_eq_left hIs0n, hGetE, hCk5]; simp
              · ftactic =>
                  have hCkNe : BitVec.zeroExtend 64
                      (BitVec.ofNat 32 (sc.edges[idxBv.toNat]'hIdxLt).curveKind) ≠ 5 := by
                    assumption
                  have hCkNe5 :
                      (sc.edges[idxBv.toNat]'hIdxLt).curveKind ≠ stepV3CurveRatBSpline := by
                    intro h5; apply hCkNe; apply BitVec.eq_of_toNat_eq
                    rw [stepV3_bv32_zext64_toNat _ hCk32, h5]; rfl
                  refine ⟨rfl, ?_⟩; dsimp only [q, stepV3BspQuery]
                  rw [ite_eq_left hIs0n, hGetE]; simp [hCkNe5]
      · ftactic =>
          have hIsNe : isPcBv ≠ 0 := by assumption
          have hIsNen : isPcBv.toNat ≠ 0 := fun h => hIsNe (BitVec.eq_of_toNat_eq h)
          have hIdxLt : idxBv.toNat < sc.pcurves.length := by
            rw [ite_eq_right hIsNen] at hIdx; exact hIdx
          have hPca' := hPcaOf (by omega)
          have hPc := hPca'.2 idxBv.toNat hIdxLt
          rw [← stepV3_bv64_mul_eq pcP idxBv 32] at hPc
          rcases hPc with ⟨_, hDeg32, hPst32, hPcnt32, hKst32, hKcnt32,
            _, lDeg, lPst, lPcnt, lKst, lKcnt⟩
          have hGetP : sc.pcurves.getD idxBv.toNat default = sc.pcurves[idxBv.toNat]'hIdxLt :=
            stepV3GetD_eq_getElem sc.pcurves _ hIdxLt
          apply stepV3_wp_load64 lpcP; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lDeg; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lPst; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lPcnt; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lKst; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load32 lKcnt; sym => fsteps_nogrp; ftactic =>
          apply stepV3_wp_load64 lnp2
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨rfl,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_right hIsNen, hGetP]
                   exact stepV3_bv32_zext64_toNat _ hDeg32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_right hIsNen, hGetP]
                   exact stepV3_bv32_zext64_toNat _ hPst32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_right hIsNen, hGetP]
                   exact stepV3_bv32_zext64_toNat _ hPcnt32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_right hIsNen, hGetP]
                   exact stepV3_bv32_zext64_toNat _ hKst32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_right hIsNen, hGetP]
                   exact stepV3_bv32_zext64_toNat _ hKcnt32,
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_right hIsNen],
                by dsimp only [q, stepV3BspQuery]; rw [ite_eq_right hIsNen]; simp⟩

#assert_std3 StepV3HoldQ
#assert_std3 stepV3_wp_call_check_ax2
#assert_std3 stepV3_wp_call_validate_bspline
#assert_std3 stepV3_bv64_ne_zero_pos
#assert_std3 stepV3_bv64_not_gt_maxCount
#assert_std3 stepV3_bv64_ofInt_slt_true
#assert_std3 stepV3_bv64_ofInt_slt_false
#assert_std3 stepV3_bv64_ofInt_eq_zero
#assert_std3 stepV3_ptr_add_assoc
#assert_std3 brep_stepv3_check_ax2_wp
#assert_std3 brep_stepv3_validate_bspline_wp

end LeanQbe.T.Examples.BRep.Proofs
