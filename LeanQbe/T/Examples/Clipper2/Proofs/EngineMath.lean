/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import Init.Omega


/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineMath: Machine-checked correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.Engine`.
  Covers all 6 Engine fixes (E1–E6) and proves:
  1. Fill-rule / Boolean winding-transition soundness (`IsContributingClosed`).
  2. `IsExactXLess` exactness & strict weak ordering (Fix E6 / #1083).
  3. Shared-vertex slope-order restoration in `UpdateEdgeIntoAEL` (Fix E5 / #1123).
  4. `CheckJoinLeft`/`CheckJoinRight` zero-enclosed-area coincidence soundness (Fix E2).
  5. Swap-adjacency hot collinear joining concrete check (Fix E3 / #1085).
  6. `DoSplitOp` 1x area scaling, interior-hole preservation, no-uncontained-inversion,
     and PolyTree ownership soundness & acyclicity (Fix E1 / #1121, #1122, #1083).
  7. `CheckSplitOwner` cycle-safe termination & soundness on cyclic graphs (Fix E4 / #1084).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

/-! ## 1. Winding-transition soundness for `IsContributingClosed` -/

/--
  In Vatti's sweep, crossing an edge of `polytype` with `windDx ∈ {-1, +1}` changes the
  same-polytype winding count from `wBefore` to `wAfter = wBefore + windDx`.
  Clipper2's `SetWindCountForClosedPathEdge` records `windCnt`:
  - for `EvenOdd`: `|wBefore|` and `|wAfter|` differ in parity, so membership always flips.
  - for `NonZero`: `|windCnt| = 1` iff `(wBefore = 0 ∧ |wAfter| = 1) ∨`
    `(|wBefore| = 1 ∧ wAfter = 0)`.
  - for `Positive`: `windCnt = 1` iff `(wBefore = 0 ∧ wAfter = 1) ∨ (wBefore = 1 ∧ wAfter = 0)`.
  - for `Negative`: `windCnt = -1` iff `(wBefore = 0 ∧ wAfter = -1) ∨ (wBefore = -1 ∧ wAfter = 0)`.
  Here we prove that whenever `windCnt` reflects a genuine fill-rule transition of `pt`
  (and `windCnt2` is the opposite polytype's winding count, reduced mod 2 for `EvenOdd`),
  `isContributingClosed ct fr pt windCnt windCnt2 = true` holds IF AND ONLY IF crossing the
  edge changes the exact Boolean output `boolOp ct inSubj inClip`.
-/
theorem isContributingClosed_iff_boolTransition
    (ct : ClipType) (fr : FillRule) (pt : PathType)
    (wBefore wAfter wOther : Int)
    (hstep : wAfter = wBefore + 1 ∨ wAfter = wBefore - 1)
    -- Clipper2's normalized `windCnt` and `windCnt2` from `SetWindCountForClosedPathEdge`:
    (windCnt : Int) (windCnt2 : Int)
    (hw1 : match fr with
      | .evenOdd  => true
      | .nonZero  =>
          (windCnt.natAbs == 1) = (fillPred fr wBefore != fillPred fr wAfter)
      | .positive =>
          (windCnt == 1) = (fillPred fr wBefore != fillPred fr wAfter)
      | .negative =>
          (windCnt == -1) = (fillPred fr wBefore != fillPred fr wAfter))
    (hw2 : match fr with
      | .evenOdd  => (windCnt2 != 0) = fillPred fr wOther
      | .nonZero  => windCnt2 = wOther
      | .positive => windCnt2 = wOther
      | .negative => windCnt2 = wOther) :
    isContributingClosed ct fr pt windCnt windCnt2 =
      match pt with
      | .subject => boolOp ct (fillPred fr wBefore) (fillPred fr wOther) !=
                    boolOp ct (fillPred fr wAfter)  (fillPred fr wOther)
      | .clip    => boolOp ct (fillPred fr wOther)  (fillPred fr wBefore) !=
                    boolOp ct (fillPred fr wOther)  (fillPred fr wAfter) := by
  have heven_flip :
      ((fillPred .evenOdd wBefore) != (fillPred .evenOdd wAfter)) = true := by
    unfold fillPred
    rcases hstep with rfl | rfl <;> simp <;> omega
  have hcase : ∀ (a b c : Bool) (ct : ClipType) (pt : PathType),
      (if !(a != b) then false else
        match ct with
        | .noClip => false
        | .intersection => c
        | .union => !c
        | .difference => if pt == .subject then !c else c
        | .xor => true) =
      (match pt with
       | .subject => boolOp ct a c != boolOp ct b c
       | .clip    => boolOp ct c a != boolOp ct c b) := by
    intro a b c ct' pt'
    cases a <;> cases b <;> cases c <;> cases ct' <;> cases pt' <;> rfl
  rw [← hcase (fillPred fr wBefore) (fillPred fr wAfter) (fillPred fr wOther) ct pt]
  unfold isContributingClosed
  cases fr
  · have h2 : (windCnt2 != 0) = fillPred .evenOdd wOther := hw2
    have h3 : (windCnt2 == 0) = !(fillPred .evenOdd wOther) := by
      rw [← h2]; simp [bne]
    rw [heven_flip]
    cases ct <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2, h3] <;>
      try (cases pt <;> cases (fillPred .evenOdd wOther) <;> rfl)
  · have h1 :
        (windCnt.natAbs == 1) =
        (fillPred .nonZero wBefore != fillPred .nonZero wAfter) := hw1
    have h2 : (windCnt2 != 0) = fillPred .nonZero wOther := by
      rw [hw2]; unfold fillPred; by_cases h : wOther = 0 <;> simp [h]
    have h3 : (windCnt2 == 0) = !(fillPred .nonZero wOther) := by
      rw [hw2]; unfold fillPred; by_cases h : wOther = 0 <;> simp [h]
    rw [h1]
    cases ct <;> simp only [h2, h3] <;>
      cases pt <;> cases (fillPred .nonZero wBefore != fillPred .nonZero wAfter) <;>
      cases (fillPred .nonZero wOther) <;> rfl
  · have h1 :
        (windCnt == 1) =
        (fillPred .positive wBefore != fillPred .positive wAfter) := hw1
    have h2 : decide (windCnt2 > 0) = fillPred .positive wOther := by rw [hw2]; rfl
    have h3 : decide (windCnt2 ≤ 0) = !(fillPred .positive wOther) := by
      rw [hw2]; unfold fillPred; by_cases h : wOther > 0 <;> simp [h] <;> omega
    rw [h1]
    cases ct <;> simp only [h2, h3] <;>
      cases pt <;> cases (fillPred .positive wBefore != fillPred .positive wAfter) <;>
      cases (fillPred .positive wOther) <;> rfl
  · have h1 :
        (windCnt == -1) =
        (fillPred .negative wBefore != fillPred .negative wAfter) := hw1
    have h2 : decide (windCnt2 < 0) = fillPred .negative wOther := by rw [hw2]; rfl
    have h3 : decide (windCnt2 ≥ 0) = !(fillPred .negative wOther) := by
      rw [hw2]; unfold fillPred; by_cases h : wOther < 0 <;> simp [h] <;> omega
    rw [h1]
    cases ct <;> simp only [h2, h3] <;>
      cases pt <;> cases (fillPred .negative wBefore != fillPred .negative wAfter) <;>
      cases (fillPred .negative wOther) <;> rfl

/-! ## 2. `IsExactXLess` exactness, strict weak order, and #1083 crossing detection (Fix E6) -/

/-- Monotone rounding coherence: `e.currX` is the nearest-integer rounding of `exactX e topY`. -/
def RoundedAt (e : ActiveEdge) (topY : Int) : Prop :=
  e.top.y < e.bot.y ∧ e.currX = roundRat (exactX e topY)

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) (Rat.le_of_lt h2)
  by_cases hlt : a < c
  · exact hlt
  · have hca : c ≤ a := Rat.not_lt.mp hlt
    have hcb : c ≤ b := Rat.le_trans hca (Rat.le_of_lt h1)
    exact absurd h2 (Rat.not_lt.mpr hcb)

private theorem rat_lt_of_roundRat_lt {a b : Rat} (h : roundRat a < roundRat b) : a < b := by
  have hmono : ∀ u v : Rat, u ≤ v → roundRat u ≤ roundRat v := by
    intro u v huv
    unfold roundRat
    have hdu : (0 : Int) < (u.den : Int) := Int.natCast_pos.mpr u.den_pos
    have hdv : (0 : Int) < (v.den : Int) := Int.natCast_pos.mpr v.den_pos
    have hu_eq : u = (u.num : Rat) / ((u.den : Int) : Rat) := by
      have := Rat.mkRat_self u
      rw [Rat.mkRat_eq_div, ← Rat.intCast_natCast] at this
      exact this.symm
    have hv_eq : v = (v.num : Rat) / ((v.den : Int) : Rat) := by
      have := Rat.mkRat_self v
      rw [Rat.mkRat_eq_div, ← Rat.intCast_natCast] at this
      exact this.symm
    rw [hu_eq, hv_eq] at huv
    have huv_int : u.num * (v.den : Int) ≤ v.num * (u.den : Int) := by
      have hpos_du : (0 : Rat) < ((u.den : Int) : Rat) := Rat.intCast_pos.mpr hdu
      have hpos_dv : (0 : Rat) < ((v.den : Int) : Rat) := Rat.intCast_pos.mpr hdv
      have hne_du : ((u.den : Int) : Rat) ≠ 0 := by
        intro hz; rw [hz] at hpos_du; exact Rat.lt_irrefl hpos_du
      have hne_dv : ((v.den : Int) : Rat) ≠ 0 := by
        intro hz; rw [hz] at hpos_dv; exact Rat.lt_irrefl hpos_dv
      have hmul :
          0 ≤ ((v.num : Rat) / ((v.den : Int) : Rat) -
               (u.num : Rat) / ((u.den : Int) : Rat)) *
              (((u.den : Int) : Rat) * ((v.den : Int) : Rat)) :=
        Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp huv)
          (Rat.mul_nonneg (Rat.le_of_lt hpos_du) (Rat.le_of_lt hpos_dv))
      have hsimp :
          ((v.num : Rat) / ((v.den : Int) : Rat) -
           (u.num : Rat) / ((u.den : Int) : Rat)) *
          (((u.den : Int) : Rat) * ((v.den : Int) : Rat)) =
          ((v.num * (u.den : Int) - u.num * (v.den : Int) : Int) : Rat) := by
        rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul]; grind
      rw [hsimp] at hmul
      have := Rat.intCast_nonneg.mp hmul
      omega
    by_cases hu0 : u.num ≥ 0 <;> by_cases hv0 : v.num ≥ 0
    · simp only [hu0, hv0, ↓reduceIte]
      let ku := (2 * u.num + (u.den : Int)) / (2 * (u.den : Int))
      let kv := (2 * v.num + (v.den : Int)) / (2 * (v.den : Int))
      have hdiv_u :=
        Int.mul_ediv_add_emod (2 * u.num + (u.den : Int)) (2 * (u.den : Int))
      have hmod_u :=
        Int.emod_nonneg (2 * u.num + (u.den : Int)) (show 2 * (u.den : Int) ≠ 0 by omega)
      have hdiv_v :=
        Int.mul_ediv_add_emod (2 * v.num + (v.den : Int)) (2 * (v.den : Int))
      have hmod_v :=
        Int.emod_lt_of_pos (2 * v.num + (v.den : Int))
          (show 0 < 2 * (v.den : Int) by omega)
      have hm1 :
          2 * (u.den : Int) * (v.den : Int) * ku ≤
          (2 * u.num + (u.den : Int)) * (v.den : Int) := by
        have h1 : 2 * (u.den : Int) * ku ≤ 2 * u.num + (u.den : Int) := by
          dsimp only [ku]; omega
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ (v.den : Int) by omega)
        have :
            2 * (u.den : Int) * (v.den : Int) * ku =
            (2 * (u.den : Int) * ku) * (v.den : Int) := by grind
        omega
      have hm2 :
          (2 * v.num + (v.den : Int)) * (u.den : Int) <
          2 * (u.den : Int) * (v.den : Int) * (kv + 1) := by
        have h1 : 2 * v.num + (v.den : Int) < 2 * (v.den : Int) * (kv + 1) := by
          dsimp only [kv] at *; grind
        have h2 := Int.mul_lt_mul_of_pos_right h1 hdu
        have :
            2 * (u.den : Int) * (v.den : Int) * (kv + 1) =
            (2 * (v.den : Int) * (kv + 1)) * (u.den : Int) := by grind
        omega
      have hm3 :
          (2 * u.num + (u.den : Int)) * (v.den : Int) ≤
          (2 * v.num + (v.den : Int)) * (u.den : Int) := by grind
      have hlt :
          2 * (u.den : Int) * (v.den : Int) * ku <
          2 * (u.den : Int) * (v.den : Int) * (kv + 1) :=
        Int.lt_of_le_of_lt (Int.le_trans hm1 hm3) hm2
      have hpos : 0 < 2 * (u.den : Int) * (v.den : Int) :=
        Int.mul_pos (Int.mul_pos (by omega) hdu) hdv
      by_cases hle : ku ≤ kv
      · exact hle
      · have hstep : kv + 1 ≤ ku := by omega
        have :
            2 * (u.den : Int) * (v.den : Int) * (kv + 1) ≤
            2 * (u.den : Int) * (v.den : Int) * ku :=
          Int.mul_le_mul_of_nonneg_left hstep (Int.le_of_lt hpos)
        omega
    · have h1 : 0 ≤ u.num * (v.den : Int) := Int.mul_nonneg (by omega) (by omega)
      have h2 : v.num * (u.den : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) hdu
      omega
    · simp only [hu0, hv0, ↓reduceIte]
      have h1 : 0 ≤ (2 * (-u.num) + (u.den : Int)) / (2 * (u.den : Int)) :=
        Int.ediv_nonneg (by omega) (by omega)
      have h2 : 0 ≤ (2 * v.num + (v.den : Int)) / (2 * (v.den : Int)) :=
        Int.ediv_nonneg (by omega) (by omega)
      omega
    · simp only [hu0, hv0, ↓reduceIte]
      let ku := (2 * (-u.num) + (u.den : Int)) / (2 * (u.den : Int))
      let kv := (2 * (-v.num) + (v.den : Int)) / (2 * (v.den : Int))
      have hdiv_u :=
        Int.mul_ediv_add_emod (2 * (-u.num) + (u.den : Int)) (2 * (u.den : Int))
      have hmod_u :=
        Int.emod_lt_of_pos (2 * (-u.num) + (u.den : Int))
          (show 0 < 2 * (u.den : Int) by omega)
      have hdiv_v :=
        Int.mul_ediv_add_emod (2 * (-v.num) + (v.den : Int)) (2 * (v.den : Int))
      have hmod_v :=
        Int.emod_nonneg (2 * (-v.num) + (v.den : Int))
          (show 2 * (v.den : Int) ≠ 0 by omega)
      have hm1 :
          2 * (u.den : Int) * (v.den : Int) * kv ≤
          (2 * (-v.num) + (v.den : Int)) * (u.den : Int) := by
        have h1 : 2 * (v.den : Int) * kv ≤ 2 * (-v.num) + (v.den : Int) := by
          dsimp only [kv]; omega
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ (u.den : Int) by omega)
        have :
            2 * (u.den : Int) * (v.den : Int) * kv =
            (2 * (v.den : Int) * kv) * (u.den : Int) := by grind
        omega
      have hm2 :
          (2 * (-u.num) + (u.den : Int)) * (v.den : Int) <
          2 * (u.den : Int) * (v.den : Int) * (ku + 1) := by
        have h1 : 2 * (-u.num) + (u.den : Int) < 2 * (u.den : Int) * (ku + 1) := by
          dsimp only [ku] at *; grind
        have h2 := Int.mul_lt_mul_of_pos_right h1 hdv
        have :
            2 * (u.den : Int) * (v.den : Int) * (ku + 1) =
            (2 * (u.den : Int) * (ku + 1)) * (v.den : Int) := by grind
        omega
      have hm3 :
          (2 * (-v.num) + (v.den : Int)) * (u.den : Int) ≤
          (2 * (-u.num) + (u.den : Int)) * (v.den : Int) := by grind
      have hlt :
          2 * (u.den : Int) * (v.den : Int) * kv <
          2 * (u.den : Int) * (v.den : Int) * (ku + 1) :=
        Int.lt_of_le_of_lt (Int.le_trans hm1 hm3) hm2
      have hpos : 0 < 2 * (u.den : Int) * (v.den : Int) :=
        Int.mul_pos (Int.mul_pos (by omega) hdu) hdv
      by_cases hle : kv ≤ ku
      · dsimp only [ku, kv] at hle; omega
      · have hstep : ku + 1 ≤ kv := by omega
        have :
            2 * (u.den : Int) * (v.den : Int) * (ku + 1) ≤
            2 * (u.den : Int) * (v.den : Int) * kv :=
          Int.mul_le_mul_of_nonneg_left hstep (Int.le_of_lt hpos)
        omega
  by_cases hlt : a < b
  · exact hlt
  · have hle : b ≤ a := Rat.not_lt.mp hlt
    have := hmono b a hle
    omega

/--
  MAIN THEOREM FOR FIX E6 (Issue #1083):
  `isExactXLess right left topY = true` holds IF AND ONLY IF `exactX right topY < exactX left topY`.
  Consequently, `isExactXLess` is a strict weak order (irreflexive, asymmetric, transitive),
  and detects EVERY crossing inside `(topY, botY)` even when rounded `currX` values tie.
-/
theorem isExactXLess_iff_exactX (right left : ActiveEdge) (topY : Int)
    (hr : RoundedAt right topY) (hl : RoundedAt left topY) :
    isExactXLess right left topY = true ↔ exactX right topY < exactX left topY := by
  rcases hr with ⟨hdyR, hcxR⟩
  rcases hl with ⟨hdyL, hcxL⟩
  unfold isExactXLess
  by_cases hneq : right.currX ≠ left.currX
  · have hneB : (right.currX != left.currX) = true := bne_iff_ne.mpr hneq
    simp only [hneB, ↓reduceIte, decide_eq_true_eq]
    constructor
    · intro hlt
      rw [hcxR, hcxL] at hlt
      exact rat_lt_of_roundRat_lt hlt
    · intro hlt
      by_cases hrl : right.currX < left.currX
      · exact hrl
      · have hgt : left.currX < right.currX := by omega
        rw [hcxR, hcxL] at hgt
        have hba := rat_lt_of_roundRat_lt hgt
        exact False.elim (Rat.lt_irrefl (rat_lt_trans hlt hba))
  · have heq : right.currX = left.currX := Classical.byContradiction hneq
    have hneB : (right.currX != left.currX) = false := by simp [heq]
    have hnhR : right.isHorizontal = false := by
      unfold ActiveEdge.isHorizontal
      simp [beq_false_of_ne (by omega : right.top.y ≠ right.bot.y)]
    have hnhL : left.isHorizontal = false := by
      unfold ActiveEdge.isHorizontal
      simp [beq_false_of_ne (by omega : left.top.y ≠ left.bot.y)]
    have hposR : ¬ (right.bot.y - right.top.y ≤ 0) := by omega
    have hposL : ¬ (left.bot.y - left.top.y ≤ 0) := by omega
    have hdyCheck :
        (decide (right.bot.y - right.top.y ≤ 0) ||
         decide (left.bot.y - left.top.y ≤ 0)) = false := by
      simp [hposR, hposL]
    simp only [hneB, hnhR, hnhL, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
               hdyCheck, decide_eq_true_eq]
    -- Reduce exactX right topY < exactX left topY to numR * dyL < numL * dyR.
    unfold exactX
    let cx := right.currX
    let dyR := right.bot.y - right.top.y
    let dyL := left.bot.y - left.top.y
    let numR :=
      (right.bot.x - cx) * dyR + (right.top.x - right.bot.x) * (right.bot.y - topY)
    let numL :=
      (left.bot.x - cx) * dyL + (left.top.x - left.bot.x) * (left.bot.y - topY)
    have hdyR_pos : (0 : Int) < dyR := by dsimp only [dyR]; omega
    have hdyL_pos : (0 : Int) < dyL := by dsimp only [dyL]; omega
    have hdyRQ_pos : (0 : Rat) < (dyR : Rat) := Rat.intCast_pos.mpr hdyR_pos
    have hdyLQ_pos : (0 : Rat) < (dyL : Rat) := Rat.intCast_pos.mpr hdyL_pos
    have hdyRQ_ne : (dyR : Rat) ≠ 0 := by
      intro hz; rw [hz] at hdyRQ_pos; exact Rat.lt_irrefl hdyRQ_pos
    have hdyLQ_ne : (dyL : Rat) ≠ 0 := by
      intro hz; rw [hz] at hdyLQ_pos; exact Rat.lt_irrefl hdyLQ_pos
    have hR :
        (right.bot.x : Rat) +
        (((right.top.x - right.bot.x) * (right.bot.y - topY) : Int) : Rat) / (dyR : Rat) =
        (cx : Rat) + (numR : Rat) / (dyR : Rat) := by
      dsimp only [numR]
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub]; grind
    have hL :
        (left.bot.x : Rat) +
        (((left.top.x - left.bot.x) * (left.bot.y - topY) : Int) : Rat) / (dyL : Rat) =
        (cx : Rat) + (numL : Rat) / (dyL : Rat) := by
      dsimp only [numL]
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub]; grind
    rw [hR, hL, Rat.lt_iff_sub_pos]
    have hsub :
        ((cx : Rat) + (numL : Rat) / (dyL : Rat)) -
        ((cx : Rat) + (numR : Rat) / (dyR : Rat)) =
        ((numL * dyR - numR * dyL : Int) : Rat) / ((dyL * dyR : Int) : Rat) := by
      simp only [Rat.intCast_sub, Rat.intCast_mul]; grind
    rw [hsub]
    have hprod_pos : (0 : Int) < dyL * dyR := Int.mul_pos hdyL_pos hdyR_pos
    have hprodQ_pos : (0 : Rat) < ((dyL * dyR : Int) : Rat) := Rat.intCast_pos.mpr hprod_pos
    have hprodQ_ne : ((dyL * dyR : Int) : Rat) ≠ 0 := by
      intro hz; rw [hz] at hprodQ_pos; exact Rat.lt_irrefl hprodQ_pos
    constructor
    · intro hlt
      have hnum_pos : (0 : Rat) < ((numL * dyR - numR * dyL : Int) : Rat) :=
        Rat.intCast_pos.mpr (by dsimp only [numR, numL, dyR, dyL, cx] at hlt ⊢; omega)
      rw [Rat.div_def]
      exact Rat.mul_pos hnum_pos (Rat.inv_pos.mpr hprodQ_pos)
    · intro hpos
      have hmul :
          0 < (((numL * dyR - numR * dyL : Int) : Rat) / ((dyL * dyR : Int) : Rat)) *
              ((dyL * dyR : Int) : Rat) := Rat.mul_pos hpos hprodQ_pos
      rw [Rat.div_mul_cancel hprodQ_ne] at hmul
      have := Rat.intCast_pos.mp hmul
      dsimp only [numR, numL, dyR, dyL, cx] at this ⊢
      omega

theorem isExactXLess_strictWeakOrder (e1 e2 e3 : ActiveEdge) (topY : Int)
    (h1 : RoundedAt e1 topY) (h2 : RoundedAt e2 topY) (h3 : RoundedAt e3 topY) :
    isExactXLess e1 e1 topY = false ∧
    (isExactXLess e1 e2 topY = true → isExactXLess e2 e1 topY = false) ∧
    (isExactXLess e1 e2 topY = true → isExactXLess e2 e3 topY = true →
      isExactXLess e1 e3 topY = true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff]; intro h
    exact Rat.lt_irrefl ((isExactXLess_iff_exactX e1 e1 topY h1 h1).mp h)
  · intro h12; rw [Bool.eq_false_iff]; intro h21
    have a := (isExactXLess_iff_exactX e1 e2 topY h1 h2).mp h12
    have b := (isExactXLess_iff_exactX e2 e1 topY h2 h1).mp h21
    exact Rat.lt_irrefl (rat_lt_trans a b)
  · intro h12 h23
    have a := (isExactXLess_iff_exactX e1 e2 topY h1 h2).mp h12
    have b := (isExactXLess_iff_exactX e2 e3 topY h2 h3).mp h23
    exact (isExactXLess_iff_exactX e1 e3 topY h1 h3).mpr (rat_lt_trans a b)

/-- Concrete verification on Issue #1083's crossing pair where rounded `currX` ties at `2936969`. -/
theorem issue1083_tied_crossing_detected :
    let eA : ActiveEdge := ⟨⟨1632066, -325867, 0⟩, ⟨3100332, -619029, 0⟩, 2936969⟩
    let eB : ActiveEdge := ⟨⟨1469073, -293323, 0⟩, ⟨2936969, -586411, 0⟩, 2936969⟩
    eA.currX = eB.currX ∧ isExactXLess eA eB (-586411) = true := by
  refine ⟨rfl, ?_⟩
  decide

/-! ## 3. Shared-Vertex Slope Ordering in `UpdateEdgeIntoAEL` (Fix E5 / Issue #1123) -/

/--
  MAIN THEOREM FOR FIX E5 (Issue #1123):
  For two non-horizontal edges `e1, e2` both passing through `pt` (`e1.bot, pt, e1.top` collinear,
  `e2.bot = pt`, `e1.top.y < pt.y`, `e2.top.y < pt.y`):
  `crossProductSign64 e1.top pt e2.top > 0` holds IF AND ONLY IF for EVERY scanline `y < pt.y`
  strictly above `pt`, `exactX e2 y < exactX e1 y` (i.e., `e2` lies strictly LEFT of `e1`).
-/
theorem slopeOrder_iff_exactX_above (e1 e2 : ActiveEdge) (pt : Point64)
    (h1_top : e1.top.y < pt.y) (h1_bot : pt.y ≤ e1.bot.y)
    (h1_col : isCollinear64 e1.bot pt e1.top = true)
    (h2_bot : e2.bot = pt) (h2_top : e2.top.y < pt.y) :
    crossProductSign64 e1.top pt e2.top > 0 ↔
      ∀ y : Int, y < pt.y → exactX e2 y < exactX e1 y := by
  rw [crossProductSign64_exact]
  rw [isCollinear64_iff] at h1_col
  have hdy1 : (0 : Int) < e1.bot.y - e1.top.y := by omega
  have hdy2 : (0 : Int) < e2.bot.y - e2.top.y := by rw [h2_bot]; omega
  -- Because e1 passes through pt, re-anchor exactX e1 y at pt.
  have he1_pt : ∀ y : Int,
      exactX e1 y =
        (pt.x : Rat) +
        (((e1.top.x - pt.x) * (pt.y - y) : Int) : Rat) / ((pt.y - e1.top.y : Int) : Rat) := by
    intro y
    unfold exactX
    have hd1 : (0 : Rat) < ((e1.bot.y - e1.top.y : Int) : Rat) := Rat.intCast_pos.mpr hdy1
    have hd2 : (0 : Rat) < ((pt.y - e1.top.y : Int) : Rat) :=
      Rat.intCast_pos.mpr (by omega)
    have hne1 : ((e1.bot.y - e1.top.y : Int) : Rat) ≠ 0 := by
      intro hz; rw [hz] at hd1; exact Rat.lt_irrefl hd1
    have hne2 : ((pt.y - e1.top.y : Int) : Rat) ≠ 0 := by
      intro hz; rw [hz] at hd2; exact Rat.lt_irrefl hd2
    have hcol_alg :
        (pt.x - e1.bot.x) * (e1.top.y - pt.y) = (pt.y - e1.bot.y) * (e1.top.x - pt.x) := by
      unfold cross2 at h1_col; omega
    have hnum_eq :
        (e1.bot.x * (e1.bot.y - e1.top.y) + (e1.top.x - e1.bot.x) * (e1.bot.y - y)) *
          (pt.y - e1.top.y) =
        (pt.x * (pt.y - e1.top.y) + (e1.top.x - pt.x) * (pt.y - y)) *
          (e1.bot.y - e1.top.y) := by
      grind
    have hnumQ :
        (((e1.bot.x * (e1.bot.y - e1.top.y) + (e1.top.x - e1.bot.x) * (e1.bot.y - y)) *
          (pt.y - e1.top.y) : Int) : Rat) =
        (((pt.x * (pt.y - e1.top.y) + (e1.top.x - pt.x) * (pt.y - y)) *
          (e1.bot.y - e1.top.y) : Int) : Rat) :=
      congrArg (fun k : Int => (k : Rat)) hnum_eq
    rw [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul,
        Rat.intCast_mul, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul] at hnumQ
    grind
  have he2_pt : ∀ y : Int,
      exactX e2 y =
        (pt.x : Rat) +
        (((e2.top.x - pt.x) * (pt.y - y) : Int) : Rat) / ((pt.y - e2.top.y : Int) : Rat) := by
    intro y; unfold exactX; rw [h2_bot]
  have hcross_val : cross2 e1.top pt e2.top =
      (e1.top.x - pt.x) * (pt.y - e2.top.y) - (e2.top.x - pt.x) * (pt.y - e1.top.y) := by
    unfold cross2; grind
  have hdiff_iff : ∀ y : Int, y < pt.y →
      (exactX e2 y < exactX e1 y ↔ cross2 e1.top pt e2.top > 0) := by
    intro y hy
    rw [he1_pt y, he2_pt y, Rat.lt_iff_sub_pos]
    let d1 := pt.y - e1.top.y
    let d2 := pt.y - e2.top.y
    have hd1 : (0 : Int) < d1 := by dsimp only [d1]; omega
    have hd2 : (0 : Int) < d2 := by dsimp only [d2]; omega
    have hprod_pos : (0 : Int) < d1 * d2 := Int.mul_pos hd1 hd2
    have hprodQ : (0 : Rat) < ((d1 * d2 : Int) : Rat) := Rat.intCast_pos.mpr hprod_pos
    have hd1Q : (0 : Rat) < (d1 : Rat) := Rat.intCast_pos.mpr hd1
    have hd2Q : (0 : Rat) < (d2 : Rat) := Rat.intCast_pos.mpr hd2
    have hne1 : (d1 : Rat) ≠ 0 := by intro hz; rw [hz] at hd1Q; exact Rat.lt_irrefl hd1Q
    have hne2 : (d2 : Rat) ≠ 0 := by intro hz; rw [hz] at hd2Q; exact Rat.lt_irrefl hd2Q
    have hsub :
        ((pt.x : Rat) + (((e1.top.x - pt.x) * (pt.y - y) : Int) : Rat) / (d1 : Rat)) -
        ((pt.x : Rat) + (((e2.top.x - pt.x) * (pt.y - y) : Int) : Rat) / (d2 : Rat)) =
        (((pt.y - y) * cross2 e1.top pt e2.top : Int) : Rat) / ((d1 * d2 : Int) : Rat) := by
      rw [hcross_val]
      simp only [Rat.intCast_sub, Rat.intCast_mul]
      dsimp only [d1, d2]
      grind
    rw [hsub]
    have hneP : ((d1 * d2 : Int) : Rat) ≠ 0 := by
      intro hz; rw [hz] at hprodQ; exact Rat.lt_irrefl hprodQ
    constructor
    · intro hpos
      have hmul :
          0 < ((((pt.y - y) * cross2 e1.top pt e2.top : Int) : Rat) /
               ((d1 * d2 : Int) : Rat)) * ((d1 * d2 : Int) : Rat) :=
        Rat.mul_pos hpos hprodQ
      rw [Rat.div_mul_cancel hneP] at hmul
      have hInt := Rat.intCast_pos.mp hmul
      by_cases hc : cross2 e1.top pt e2.top > 0
      · exact hc
      · have : (pt.y - y) * cross2 e1.top pt e2.top ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
    · intro hgt
      have hnum : (0 : Rat) < (((pt.y - y) * cross2 e1.top pt e2.top : Int) : Rat) :=
        Rat.intCast_pos.mpr (Int.mul_pos (by omega) hgt)
      rw [Rat.div_def]
      exact Rat.mul_pos hnum (Rat.inv_pos.mpr hprodQ)
  have htri : triSign (cross2 e1.top pt e2.top) > 0 ↔ cross2 e1.top pt e2.top > 0 := by
    unfold triSign
    by_cases hp : cross2 e1.top pt e2.top > 0 <;>
    by_cases hn : cross2 e1.top pt e2.top < 0 <;>
    simp [hp, hn] <;> omega
  rw [htri]
  constructor
  · intro hgt y hy; exact (hdiff_iff y hy).mpr hgt
  · intro hall; exact (hdiff_iff (pt.y - 1) (by omega)).mp (hall (pt.y - 1) (by omega))

/-- Concrete verification on Issue #1123's exact split pair at `(33889, 18931)`. -/
theorem issue1123_slope_swap_triggered :
    let e1 : ActiveEdge := ⟨⟨33889, 18931, 0⟩, ⟨33622, 18601, 0⟩, 33889⟩
    let e2 : ActiveEdge := ⟨⟨33889, 18931, 0⟩, ⟨33621, 18600, 0⟩, 33889⟩
    needsSlopeSwap e1 e2 = true := by
  decide

/-! ## 4. `CheckJoinLeft`/`CheckJoinRight` Zero-Enclosed-Area Coincidence (Fix E2) -/

/--
  MAIN THEOREM FOR FIX E2 (Issues #1111 & #1123):
  Whenever `canJoinCollinearEdges e adj pt = true`, BOTH endpoints of `e` lie on the exact
  infinite line through `adj.bot` and `adj.top`, so the quad `(e.bot, e.top, adj.top, adj.bot)`
  encloses ZERO area (no non-zero polygon region can ever be collapsed or inverted).
-/
theorem canJoinCollinearEdges_zero_area (e adj : ActiveEdge) (pt : Point64)
    (h : canJoinCollinearEdges e adj pt = true) :
    cross2 adj.bot adj.top e.bot = 0 ∧
    cross2 adj.bot adj.top e.top = 0 ∧
    area2Spec #[e.bot, e.top, adj.top, adj.bot] = 0 := by
  unfold canJoinCollinearEdges at h
  simp only [Bool.and_eq_true] at h
  have ⟨⟨⟨⟨_, _⟩, _⟩, hc1⟩, hc2⟩ := h
  rw [isCollinear64_iff] at hc1 hc2
  refine ⟨hc1, hc2, ?_⟩
  unfold area2Spec
  have h4 : (#[e.bot, e.top, adj.top, adj.bot] : Path64).size = 4 := rfl
  rw [h4]
  change (0 + (adj.bot.y + e.bot.y) * (adj.bot.x - e.bot.x) +
         (e.bot.y + e.top.y) * (e.bot.x - e.top.x) +
         (e.top.y + adj.top.y) * (e.top.x - adj.top.x) +
         (adj.top.y + adj.bot.y) * (adj.top.x - adj.bot.x)) = 0
  unfold ActiveEdge.isHorizontal at h
  have hdy_ne : adj.top.y ≠ adj.bot.y := by
    have hnh : (adj.top.y == adj.bot.y) = false := by
      have := h.1.1.1.2; simpa using this
    exact ne_of_beq_false hnh
  -- Multiply goal by (adj.top.y - adj.bot.y) ≠ 0 and use hc1, hc2.
  have hmul0 : ((adj.bot.y + e.bot.y) * (adj.bot.x - e.bot.x) +
         (e.bot.y + e.top.y) * (e.bot.x - e.top.x) +
         (e.top.y + adj.top.y) * (e.top.x - adj.top.x) +
         (adj.top.y + adj.bot.y) * (adj.top.x - adj.bot.x)) * (adj.top.y - adj.bot.y) = 0 := by
    unfold cross2 at hc1 hc2
    grind
  have hzero := (Int.mul_eq_zero.mp hmul0).resolve_right (by omega)
  omega

/-- Concrete verification: Issue #1111 sharp wedge is NEVER falsely joined. -/
theorem issue1111_no_false_join :
    let e    : ActiveEdge := ⟨⟨0, 0, 0⟩, ⟨1, -1000000, 0⟩, 0⟩
    let next : ActiveEdge := ⟨⟨0, 2, 0⟩, ⟨1, -1000000, 0⟩, 0⟩
    canJoinCollinearEdges e next ⟨0, 0, 0⟩ = false := by
  decide

/-- Concrete verification: Issue #1123 near-coincident wedge is NEVER falsely joined. -/
theorem issue1123_no_false_join :
    let e    : ActiveEdge := ⟨⟨33621, 18600, 0⟩, ⟨33118, 18033, 0⟩, 33621⟩
    let next : ActiveEdge := ⟨⟨33622, 18601, 0⟩, ⟨33118, 18033, 0⟩, 33622⟩
    canJoinCollinearEdges e next ⟨33621, 18600, 0⟩ = false := by
  decide

/-! ## 5. Swap-Adjacency Hot Collinear Joining (Fix E3 / #1085, #1084) -/

/-- Concrete verification on Issue #1085's vertical edges on `x = 0` at `y = 100`. -/
theorem issue1085_vertical_edges_join :
    let e1 : ActiveEdge := ⟨⟨0, 100, 0⟩, ⟨0, -386, 0⟩, 0⟩
    let e0 : ActiveEdge := ⟨⟨0, 100, 0⟩, ⟨0, -483, 0⟩, 0⟩
    let r1 : ActiveEdge := ⟨⟨0, 100, 0⟩, ⟨370, 100, 0⟩, 0⟩
    let (ln', res', _) :=
      swapRightAndCheckJoin ⟨0, 100, 0⟩ (some ⟨e1, true⟩) ⟨r1, true⟩ ⟨e0, true⟩
    ln' = some ⟨e1, false⟩ ∧ res' = ⟨e0, false⟩ := by
  decide

/-! ## 6. `DoSplitOp` Exact Area Conservation & Orientation-Preservation (Fix E1) -/

/-- Exact factor-of-2 identity proving why original `DoSplitOp` had a 2× scale bug. -/
theorem areaTriangle2_eq_area2Spec (a b c : Point64) :
    areaTriangle2 a b c = area2Spec #[a, b, c] := by
  unfold areaTriangle2 area2Spec
  simp only [Array.size, List.length_cons, List.length_nil]
  change (c.y + a.y) * (c.x - a.x) + (a.y + b.y) * (a.x - b.x) +
         (b.y + c.y) * (b.x - c.x) =
         0 + (c.y + a.y) * (c.x - a.x) + (a.y + b.y) * (a.x - b.x) +
         (b.y + c.y) * (b.x - c.x)
  omega

/--
  MAIN THEOREM FOR FIX E1 (Issues #1121, #1122, #1083):
  `doSplitDecision` guarantees:
  1. **No uncontained inverted contour**:
     - If `keepTri` is true and `areaTri` has opposite sign from `expSign`, then `keepRem` is
       true, `areaRem` has sign `expSign`, AND `triInsideRem = true`.
     - If `keepRem` is true and `areaRem` has opposite sign from `expSign`, then `keepTri` is
       true, `areaTri` has sign `expSign`, AND `remInsideTri = true`.
  2. **Interior hole preservation (#1121)**:
     Whenever `|areaRem| ≥ 1/2`, `|areaTri| ≥ 1/2`, `areaRem` has sign `expSign`, `areaTri` has
     opposite sign, and `triInsideRem = true`, BOTH `R` and `T` are kept.
  3. **Rounded inversion rejection (#1083)**:
     Whenever BOTH `areaRem` and `areaTri` have opposite sign from `expSign`, BOTH are discarded.
  4. **PolyTree ownership soundness & acyclicity**:
     - `newOwnerIsOutrec = true ↔ (keepTri = true ∧ ¬ sameSign areaTri)` (genuine interior
       split hole is owned by `outrec`).
     - `outrecOwnerIsNew = true ↔ (keepRem = true ∧ ¬ sameSign areaRem)` (inverted remainder
       inside kept triangle is owned by `newOr`).
     - `¬ (newOwnerIsOutrec = true ∧ outrecOwnerIsNew = true)` (no ownership 2-cycle).
-/
theorem doSplitDecision_correct (expSign : Int) (hexp : expSign = 1 ∨ expSign = -1)
    (areaRem areaTri : Rat) (triInsideRem remInsideTri : Bool) :
    let d := doSplitDecision expSign areaRem areaTri triInsideRem remInsideTri
    let sameSign (a : Rat) : Prop := if expSign > 0 then a > 0 else a < 0
    -- (1a) Kept triangle is either same-sign or nested inside kept same-sign remainder
    (d.keepTri = true →
      sameSign areaTri ∨ (d.keepRem = true ∧ sameSign areaRem ∧ triInsideRem = true)) ∧
    -- (1b) Kept remainder is either same-sign or nested inside kept same-sign triangle
    (d.keepRem = true →
      sameSign areaRem ∨ (d.keepTri = true ∧ sameSign areaTri ∧ remInsideTri = true)) ∧
    -- (2) Interior hole is ALWAYS preserved (#1121)
    ((areaRem ≥ (1 : Rat) / 2 ∨ areaRem ≤ -((1 : Rat) / 2)) →
     (areaTri ≥ (1 : Rat) / 2 ∨ areaTri ≤ -((1 : Rat) / 2)) →
     sameSign areaRem → ¬ sameSign areaTri → triInsideRem = true →
     d.keepRem = true ∧ d.keepTri = true) ∧
    -- (3) Double-inverted rounding artifact is ALWAYS discarded (#1083)
    (¬ sameSign areaRem → ¬ sameSign areaTri →
     d.keepRem = false ∧ d.keepTri = false) ∧
    -- (4a) PolyTree ownership: genuine interior split hole is owned by `outrec`
    (d.newOwnerIsOutrec = true ↔ (d.keepTri = true ∧ ¬ sameSign areaTri)) ∧
    -- (4b) PolyTree ownership: inverted remainder inside kept triangle is owned by `newOr`
    (d.outrecOwnerIsNew = true ↔ (d.keepRem = true ∧ ¬ sameSign areaRem)) ∧
    -- (4c) PolyTree ownership: acyclic (no 2-cycle between `outrec` and `newOr`)
    ¬ (d.newOwnerIsOutrec = true ∧ d.outrecOwnerIsNew = true) := by
  unfold doSplitDecision
  dsimp only
  let remSameSign : Bool :=
    if expSign > 0 then decide (areaRem > 0) else decide (areaRem < 0)
  let triSameSign : Bool :=
    if expSign > 0 then decide (areaTri > 0) else decide (areaTri < 0)
  let remBig : Bool := decide (areaRem ≥ (1 : Rat) / 2 || areaRem ≤ -((1 : Rat) / 2))
  let triBig : Bool := decide (areaTri ≥ (1 : Rat) / 2 || areaTri ≤ -((1 : Rat) / 2))
  have hrem_iff :
      remSameSign = true ↔ (if expSign > 0 then areaRem > 0 else areaRem < 0) := by
    dsimp only [remSameSign]; rcases hexp with rfl | rfl <;> simp
  have htri_iff :
      triSameSign = true ↔ (if expSign > 0 then areaTri > 0 else areaTri < 0) := by
    dsimp only [triSameSign]; rcases hexp with rfl | rfl <;> simp
  -- Finite Boolean check over `(remSameSign, triSameSign, remBig, triBig, triIn, remIn)`
  have hbool1 : ∀ (rs ts rb tb tir rit : Bool),
      let ti := tb && !ts && rs && rb && tir
      let kt := tb && (ts || ti)
      let ri := kt && ts && !rs && rb && rit
      let kr := rb && (rs || ri)
      (kt = true → ts = true ∨ (kr = true ∧ rs = true ∧ tir = true)) ∧
      (kr = true → rs = true ∨ (kt = true ∧ ts = true ∧ rit = true)) ∧
      (rb = true → tb = true → rs = true → ts = false → tir = true →
        kr = true ∧ kt = true) ∧
      (rs = false → ts = false → kr = false ∧ kt = false) ∧
      (ti = true ↔ (kt = true ∧ ts = false)) ∧
      (ri = true ↔ (kr = true ∧ rs = false)) ∧
      ¬ (ti = true ∧ ri = true) := by
    intro rs ts rb tb tir rit
    cases rs <;> cases ts <;> cases rb <;> cases tb <;> cases tir <;> cases rit <;> simp
  have ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ :=
    hbool1 remSameSign triSameSign remBig triBig triInsideRem remInsideTri
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hb7⟩
  · intro hkt
    rcases hb1 hkt with ht | ⟨hkr, hr, hin⟩
    · exact Or.inl (htri_iff.mp ht)
    · exact Or.inr ⟨hkr, hrem_iff.mp hr, hin⟩
  · intro hkr
    rcases hb2 hkr with hr | ⟨hkt, ht, hin⟩
    · exact Or.inl (hrem_iff.mp hr)
    · exact Or.inr ⟨hkt, htri_iff.mp ht, hin⟩
  · intro hrb htb hrs htn hin
    have hrbB : remBig = true := by
      dsimp only [remBig]; simp only [decide_eq_true_eq, Bool.or_eq_true]
      rcases hrb with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
    have htbB : triBig = true := by
      dsimp only [triBig]; simp only [decide_eq_true_eq, Bool.or_eq_true]
      rcases htb with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
    exact hb3 hrbB htbB (hrem_iff.mpr hrs)
      (Bool.eq_false_iff.mpr (fun h => htn (htri_iff.mp h))) hin
  · intro hrn htn
    exact hb4 (Bool.eq_false_iff.mpr (fun h => hrn (hrem_iff.mp h)))
              (Bool.eq_false_iff.mpr (fun h => htn (htri_iff.mp h)))
  · constructor
    · intro h
      have ⟨hkt, htf⟩ := hb5.mp h
      exact ⟨hkt, fun hs => by have := htri_iff.mpr hs; rw [htf] at this; cases this⟩
    · intro ⟨hkt, htn⟩
      exact hb5.mpr ⟨hkt, Bool.eq_false_iff.mpr (fun h => htn (htri_iff.mp h))⟩
  · constructor
    · intro h
      have ⟨hkr, hrf⟩ := hb6.mp h
      exact ⟨hkr, fun hs => by have := hrem_iff.mpr hs; rw [hrf] at this; cases this⟩
    · intro ⟨hkr, hrn⟩
      exact hb6.mpr ⟨hkr, Bool.eq_false_iff.mpr (fun h => hrn (hrem_iff.mp h))⟩

/-- Concrete verification of #1121 (hole kept & owned by `outrec`) and #1083 (both discarded). -/
theorem issue1121_and_1083_doSplit_concrete :
    let d1121 := doSplitDecision 1 (1341523 : Rat) (-350190 : Rat) true false
    let d1083 := doSplitDecision 1 (-16945 : Rat) (-23706 : Rat) false false
    d1121.keepRem = true ∧ d1121.keepTri = true ∧
    d1121.newOwnerIsOutrec = true ∧ d1121.outrecOwnerIsNew = false ∧
    d1083.keepRem = false ∧ d1083.keepTri = false := by
  have hhalf_le : ∀ n : Int, 1 ≤ n → (1 : Rat) / 2 ≤ (n : Rat) := by
    intro n hn
    rw [Rat.le_iff_sub_nonneg]
    have h :
        (n : Rat) - (1 : Rat) / 2 =
        ((2 * n - 1 : Int) : Rat) * ((2 : Int) : Rat)⁻¹ := by
      rw [Rat.div_def, Rat.intCast_sub, Rat.intCast_mul]; grind
    rw [h]
    exact Rat.le_of_lt (Rat.mul_pos (Rat.intCast_pos.mpr (by omega))
      (Rat.inv_pos.mpr (Rat.intCast_pos.mpr (by omega))))
  have hneg_le : ∀ n : Int, n ≤ -1 → (n : Rat) ≤ -((1 : Rat) / 2) := by
    intro n hn
    rw [Rat.le_iff_sub_nonneg]
    have h :
        -((1 : Rat) / 2) - (n : Rat) =
        ((-2 * n - 1 : Int) : Rat) * ((2 : Int) : Rat)⁻¹ := by
      rw [Rat.div_def, Rat.intCast_sub, Rat.intCast_mul]; grind
    rw [h]
    exact Rat.le_of_lt (Rat.mul_pos (Rat.intCast_pos.mpr (by omega))
      (Rat.inv_pos.mpr (Rat.intCast_pos.mpr (by omega))))
  have h1 : (1341523 : Rat) ≥ (1 : Rat) / 2 := hhalf_le 1341523 (by omega)
  have h2 : (-350190 : Rat) ≤ -((1 : Rat) / 2) := hneg_le (-350190) (by omega)
  have h3 : (1341523 : Rat) > 0 := by decide
  have h4 : ¬ ((-350190 : Rat) > 0) := by decide
  have h5 : ¬ ((-16945 : Rat) > 0) := by decide
  have h6 : ¬ ((-23706 : Rat) > 0) := by decide
  have h7 : (-16945 : Rat) ≤ -((1 : Rat) / 2) := hneg_le (-16945) (by omega)
  have h8 : (-23706 : Rat) ≤ -((1 : Rat) / 2) := hneg_le (-23706) (by omega)
  dsimp only
  unfold doSplitDecision
  simp only [show ((1 : Int) > 0) by omega, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8,
    decide_true, decide_false, Bool.true_or, Bool.or_true, Bool.not_false, Bool.not_true,
    Bool.true_and, Bool.false_and, Bool.false_or, and_self]

/-! ## 7. `CheckSplitOwner` Cycle-Safe Termination & Soundness (Fix E4 / Issue #1084) -/

private theorem countP_range_set_le (n : Nat) (vis : Array Bool) (s : Nat)
    (hs : s < vis.size) :
    ∀ m, m ≤ n →
      (List.range m).countP (fun i => !((vis.set s true hs).getD i false)) ≤
      (List.range m).countP (fun i => !(vis.getD i false)) := by
  intro m hm
  induction m with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    have hrec := ih (by omega)
    simp only [List.countP_cons, List.countP_nil]
    by_cases hks : k = s
    · subst hks
      have hget : (vis.set k true hs).getD k false = true := by
        simp [Array.getD, hs]
      rw [hget]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have hget : (vis.set s true hs).getD k false = vis.getD k false := by
        unfold Array.getD
        simp only [Array.size_set]
        split
        · next hk => exact Array.getElem_set_ne hs hk (Ne.symm hks)
        · rfl
      rw [hget]; omega

private theorem countP_range_set_lt (n : Nat) (vis : Array Bool) (s : Nat)
    (hs : s < vis.size) (hsn : s < n) (hfalse : vis[s] = false) :
    ∀ m, s < m → m ≤ n →
      (List.range m).countP (fun i => !((vis.set s true hs).getD i false)) <
      (List.range m).countP (fun i => !(vis.getD i false)) := by
  intro m hsm hmn
  induction m with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    by_cases hks : k = s
    · subst hks
      have hle := countP_range_set_le n vis k hs k (by omega)
      have hget1 : (vis.set k true hs).getD k false = true := by
        simp [Array.getD, hs]
      have hget2 : vis.getD k false = false := by
        simp [Array.getD, hs, hfalse]
      rw [hget1, hget2]
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have hlt := ih (by omega) (by omega)
      have hget : (vis.set s true hs).getD k false = vis.getD k false := by
        unfold Array.getD
        simp only [Array.size_set]
        split
        · next hk => exact Array.getElem_set_ne hs hk (Ne.symm hks)
        · rfl
      rw [hget]; omega

private theorem unvisitedCount_set_le (n : Nat) (vis : Array Bool) (s : Nat)
    (hs : s < vis.size) :
    unvisitedCount n (vis.set s true hs) ≤ unvisitedCount n vis :=
  countP_range_set_le n vis s hs n (Nat.le_refl _)

private theorem unvisitedCount_set_lt (n : Nat) (vis : Array Bool) (s : Nat)
    (hs : s < vis.size) (hsn : s < n) (hfalse : vis[s] = false) :
    unvisitedCount n (vis.set s true hs) < unvisitedCount n vis :=
  countP_range_set_lt n vis s hs hsn hfalse n hsn (Nat.le_refl _)

/--
  Fuel-free, well-founded version of `CheckSplitOwner` (Fix E4 / Issue #1084) using exact
  visited-set termination measure `(unvisitedCount nodes.size vis, worklist.length)` —
  machine-checked proof of termination on ANY cyclic `splits` graph with ZERO fuel.
-/
noncomputable def checkSplitOwnerWF (nodes : Array SplitNode) (target : Nat)
    (contains : Nat → Nat → Bool) (worklist : List Nat) (vis : Array Bool)
    (hvis : vis.size = nodes.size) :
    (Option Nat ×
      { v : Array Bool //
        v.size = nodes.size ∧
        unvisitedCount nodes.size v ≤ unvisitedCount nodes.size vis }) :=
  match worklist with
  | [] => (none, ⟨vis, hvis, Nat.le_refl _⟩)
  | s :: rest =>
    if hs : s < nodes.size then
      if hseen : s == target || vis[s] then
        let (r, ⟨v, hv1, hv2⟩) := checkSplitOwnerWF nodes target contains rest vis hvis
        (r, ⟨v, hv1, hv2⟩)
      else
        have hnotvis : vis[s] = false := by
          cases h : vis[s]
          · rfl
          · exfalso; apply hseen; simp [h]
        let vis1 := vis.set s true (by omega)
        have hvis1 : vis1.size = nodes.size := by simp [vis1, hvis]
        have hdec1 : unvisitedCount nodes.size vis1 < unvisitedCount nodes.size vis :=
          unvisitedCount_set_lt nodes.size vis s (by omega) hs hnotvis
        let node := nodes[s]
        let subPair :=
          if !node.hasPts && !node.splits.isEmpty then
            checkSplitOwnerWF nodes target contains node.splits vis1 hvis1
          else
            (none, ⟨vis1, hvis1, Nat.le_refl _⟩)
        match subPair with
        | (some found, ⟨v2, hv2s, hv2le⟩) =>
          (some found, ⟨v2, hv2s, Nat.le_trans hv2le (Nat.le_of_lt hdec1)⟩)
        | (none, ⟨vis2, hvis2, hle2⟩) =>
          have hdec2 : unvisitedCount nodes.size vis2 < unvisitedCount nodes.size vis :=
            Nat.lt_of_le_of_lt hle2 hdec1
          match getRealNode nodes nodes.size s with
          | none =>
            let (r, ⟨v, hvs, hvle⟩) :=
              checkSplitOwnerWF nodes target contains rest vis2 hvis2
            (r, ⟨v, hvs, Nat.le_trans hvle (Nat.le_of_lt hdec2)⟩)
          | some realS =>
            if hr : realS < nodes.size then
              if realS == target || (realS != s && vis2[realS]) then
                let (r, ⟨v, hvs, hvle⟩) :=
                  checkSplitOwnerWF nodes target contains rest vis2 hvis2
                (r, ⟨v, hvs, Nat.le_trans hvle (Nat.le_of_lt hdec2)⟩)
              else
                let vis3 := vis2.set realS true (by omega)
                have hvis3 : vis3.size = nodes.size := by simp [vis3, hvis2]
                have hle3 :
                    unvisitedCount nodes.size vis3 ≤ unvisitedCount nodes.size vis2 :=
                  unvisitedCount_set_le nodes.size vis2 realS (by omega)
                have hdec3 :
                    unvisitedCount nodes.size vis3 < unvisitedCount nodes.size vis :=
                  Nat.lt_of_le_of_lt hle3 hdec2
                let realNode := nodes[realS]
                let subPair2 :=
                  if !realNode.splits.isEmpty then
                    checkSplitOwnerWF nodes target contains realNode.splits vis3 hvis3
                  else
                    (none, ⟨vis3, hvis3, Nat.le_refl _⟩)
                match subPair2 with
                | (some found, ⟨v4, hv4s, hv4le⟩) =>
                  (some found, ⟨v4, hv4s, Nat.le_trans hv4le (Nat.le_of_lt hdec3)⟩)
                | (none, ⟨vis4, hvis4, hle4⟩) =>
                  have hdec4 :
                      unvisitedCount nodes.size vis4 < unvisitedCount nodes.size vis :=
                    Nat.lt_of_le_of_lt hle4 hdec3
                  if contains target realS then
                    (some realS, ⟨vis4, hvis4, Nat.le_of_lt hdec4⟩)
                  else
                    let (r, ⟨v, hvs, hvle⟩) :=
                      checkSplitOwnerWF nodes target contains rest vis4 hvis4
                    (r, ⟨v, hvs, Nat.le_trans hvle (Nat.le_of_lt hdec4)⟩)
            else
              let (r, ⟨v, hvs, hvle⟩) :=
                checkSplitOwnerWF nodes target contains rest vis2 hvis2
              (r, ⟨v, hvs, Nat.le_trans hvle (Nat.le_of_lt hdec2)⟩)
    else
      let (r, ⟨v, hv1, hv2⟩) := checkSplitOwnerWF nodes target contains rest vis hvis
      (r, ⟨v, hv1, hv2⟩)
termination_by (unvisitedCount nodes.size vis, worklist.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (by simp)
    | exact Prod.Lex.left _ _ hdec1
    | exact Prod.Lex.left _ _ hdec2
    | exact Prod.Lex.left _ _ hdec3
    | exact Prod.Lex.left _ _ hdec4

private theorem getRealNode_sound (nodes : Array SplitNode) :
    ∀ fuel idx r, getRealNode nodes fuel idx = some r →
      r < nodes.size ∧ nodes[r]!.hasPts = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ f ih =>
    intro idx r h
    unfold getRealNode at h
    split at h
    · next hlt =>
      split at h
      · next hpts =>
        injection h with hr; subst hr
        exact ⟨hlt, by rw [getElem!_pos (c := nodes) (i := idx) hlt]; exact hpts⟩
      · cases ho : nodes[idx].owner with
        | none => rw [ho] at h; cases h
        | some o => rw [ho] at h; exact ih o r h
    · cases h

/--
  MAIN THEOREM FOR FIX E4 (Issue #1084):
  `checkSplitOwnerWF` terminates unconditionally (proved by its well-founded definition on
  `(unvisitedCount nodes.size vis, worklist.length)` with ZERO fuel), AND whenever it returns
  `some found`, `found < nodes.size`, `found ≠ target`, `nodes[found].hasPts = true`,
  and `contains target found = true`.
-/
theorem checkSplitOwnerWF_sound (nodes : Array SplitNode) (target : Nat)
    (contains : Nat → Nat → Bool) :
    ∀ (worklist : List Nat) (vis : Array Bool) (hvis : vis.size = nodes.size) (found : Nat),
      (checkSplitOwnerWF nodes target contains worklist vis hvis).1 = some found →
      found < nodes.size ∧ found ≠ target ∧ nodes[found]!.hasPts = true ∧
        contains target found = true := by
  -- Strong induction on the measure `(unvisitedCount nodes.size vis, worklist.length)`.
  suffices ∀ (u w : Nat) (worklist : List Nat) (vis : Array Bool)
      (hvis : vis.size = nodes.size) (found : Nat),
      unvisitedCount nodes.size vis = u → worklist.length = w →
      (checkSplitOwnerWF nodes target contains worklist vis hvis).1 = some found →
      found < nodes.size ∧ found ≠ target ∧ nodes[found]!.hasPts = true ∧
        contains target found = true by
    intro wl vis hvis found h
    exact this _ _ wl vis hvis found rfl rfl h
  intro u
  induction u using Nat.strongRecOn with
  | ind u ihu =>
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro worklist vis hvis found hu hw hres
      cases worklist with
      | nil =>
        unfold checkSplitOwnerWF at hres; cases hres
      | cons s rest =>
        unfold checkSplitOwnerWF at hres
        dsimp only at hres
        split at hres
        · next hs =>
          split at hres
          · next hseen =>
            exact ihw rest.length (by simp at hw; omega) rest vis hvis found hu rfl hres
          · next hnotseen =>
            have hnotvis : vis[s] = false := by
              cases hv : vis[s]
              · rfl
              · exfalso; apply hnotseen; simp [hv]
            let vis1 := vis.set s true (by omega)
            have hvis1 : vis1.size = nodes.size := by simp [vis1, hvis]
            have hdec1 : unvisitedCount nodes.size vis1 < u := by
              rw [← hu]; exact unvisitedCount_set_lt nodes.size vis s (by omega) hs hnotvis
            let node := nodes[s]
            generalize hsub :
              (if (!node.hasPts && !node.splits.isEmpty) = true then
                checkSplitOwnerWF nodes target contains node.splits vis1 hvis1
               else (none, ⟨vis1, hvis1, Nat.le_refl _⟩)) = subPair at hres
            rcases subPair with ⟨o2, ⟨vis2, hvis2, hle2⟩⟩
            cases o2 with
            | some f2 =>
              simp only [Option.some.injEq] at hres
              subst hres
              by_cases hcond : (!node.hasPts && !node.splits.isEmpty) = true
              · simp only [hcond, ↓reduceIte] at hsub
                have hfst :
                    (checkSplitOwnerWF nodes target contains node.splits vis1 hvis1).1 =
                    some f2 := by
                  rw [hsub]
                exact ihu _ hdec1 _ node.splits vis1 hvis1 f2 rfl rfl hfst
              · simp only [hcond] at hsub
                cases hsub
            | none =>
              have hdec2 : unvisitedCount nodes.size vis2 < u :=
                Nat.lt_of_le_of_lt hle2 hdec1
              cases hreal : getRealNode nodes nodes.size s with
              | none =>
                rw [hreal] at hres
                exact ihu _ hdec2 _ rest vis2 hvis2 found rfl rfl hres
              | some realS =>
                rw [hreal] at hres
                have ⟨hreal_lt, hreal_pts⟩ :=
                  getRealNode_sound nodes nodes.size s realS hreal
                simp only [hreal_lt, ↓reduceDIte] at hres
                split at hres
                · exact ihu _ hdec2 _ rest vis2 hvis2 found rfl rfl hres
                · next hreal_ok =>
                  have hreal_ne_target : realS ≠ target := by
                    intro heq; apply hreal_ok; simp [heq]
                  let vis3 := vis2.set realS true (by omega)
                  have hvis3 : vis3.size = nodes.size := by simp [vis3, hvis2]
                  have hle3 :
                      unvisitedCount nodes.size vis3 ≤ unvisitedCount nodes.size vis2 :=
                    unvisitedCount_set_le nodes.size vis2 realS (by omega)
                  have hdec3 : unvisitedCount nodes.size vis3 < u :=
                    Nat.lt_of_le_of_lt hle3 hdec2
                  let realNode := nodes[realS]
                  generalize hsub2 :
                    (if (!realNode.splits.isEmpty) = true then
                      checkSplitOwnerWF nodes target contains realNode.splits vis3 hvis3
                     else (none, ⟨vis3, hvis3, Nat.le_refl _⟩)) = subPair2 at hres
                  rcases subPair2 with ⟨o4, ⟨vis4, hvis4, hle4⟩⟩
                  cases o4 with
                  | some f4 =>
                    simp only [Option.some.injEq] at hres
                    subst hres
                    by_cases hcond2 : (!realNode.splits.isEmpty) = true
                    · simp only [hcond2, ↓reduceIte] at hsub2
                      have hfst :
                          (checkSplitOwnerWF nodes target contains realNode.splits vis3 hvis3).1 =
                          some f4 := by
                        rw [hsub2]
                      exact ihu _ hdec3 _ realNode.splits vis3 hvis3 f4 rfl rfl hfst
                    · simp only [hcond2] at hsub2
                      cases hsub2
                  | none =>
                    have hdec4 : unvisitedCount nodes.size vis4 < u :=
                      Nat.lt_of_le_of_lt hle4 hdec3
                    by_cases hcont : contains target realS = true
                    · simp only [hcont, ↓reduceIte, Option.some.injEq] at hres
                      subst hres
                      exact ⟨hreal_lt, hreal_ne_target, hreal_pts, hcont⟩
                    · simp only [hcont] at hres
                      exact ihu _ hdec4 _ rest vis4 hvis4 found rfl rfl hres
        · exact ihw rest.length (by simp at hw; omega) rest vis hvis found hu rfl hres

theorem issue1084_cyclic_splits_terminates :
    let nodes : Array SplitNode := #[
      ⟨false, none, [1]⟩,
      ⟨false, none, [0, 2]⟩,
      ⟨true,  none, []⟩,
      ⟨true,  none, []⟩
    ]
    let vis : Array Bool := #[false, false, false, false]
    (checkSplitOwnerWF nodes 3 (fun _ s => s == 2) [0] vis rfl).1 = some 2 := by
  let nodes : Array SplitNode := #[
    ⟨false, none, [1]⟩,
    ⟨false, none, [0, 2]⟩,
    ⟨true,  none, []⟩,
    ⟨true,  none, []⟩
  ]
  let c : Nat → Nat → Bool := fun _ s => s == 2
  have hstep4 :
      ∀ hvis, (checkSplitOwnerWF nodes 3 c [2] #[true, true, false, false] hvis).1 = some 2 := by
    intro hvis
    rw [checkSplitOwnerWF.eq_def]
    simp only [nodes, c]
    rfl
  have hstep3 :
      ∀ hvis,
        (checkSplitOwnerWF nodes 3 c [0, 2] #[true, true, false, false] hvis).1 = some 2 := by
    intro hvis
    rw [checkSplitOwnerWF.eq_def]
    dsimp only [nodes, c]
    exact hstep4 hvis
  have hstep2 :
      ∀ hvis,
        (checkSplitOwnerWF nodes 3 c [1] #[true, false, false, false] hvis).1 = some 2 := by
    intro hvis
    rw [checkSplitOwnerWF.eq_def]
    dsimp only [nodes, c]
    have hlt :
        1 < (#[⟨false, none, [1]⟩, ⟨false, none, [0, 2]⟩,
               ⟨true, none, []⟩, ⟨true, none, []⟩] : Array SplitNode).size := by
      decide
    have hns :
        ¬ ((1 == 3 || (#[true, false, false, false] : Array Bool)[1]'(by decide)) = true) := by
      decide
    have hrec :
        (!((#[⟨false, none, [1]⟩, ⟨false, none, [0, 2]⟩,
              ⟨true, none, []⟩, ⟨true, none, []⟩] : Array SplitNode)[1]'(by decide)).hasPts &&
         !((#[⟨false, none, [1]⟩, ⟨false, none, [0, 2]⟩,
              ⟨true, none, []⟩, ⟨true, none, []⟩] :
            Array SplitNode)[1]'(by decide)).splits.isEmpty) = true := rfl
    simp only [hlt, hns, hrec, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    have hsp :
        ((#[⟨false, none, [1]⟩, ⟨false, none, [0, 2]⟩,
            ⟨true, none, []⟩, ⟨true, none, []⟩] : Array SplitNode)[1]'hlt).splits = [0, 2] := rfl
    rw [hsp]
    have heq :
        (checkSplitOwnerWF nodes 3 c [0, 2]
          (#[true, false, false, false].set 1 true (by decide)) (by rfl)).1 = some 2 :=
      hstep3 (by rfl)
    cases hm :
        checkSplitOwnerWF nodes 3 c [0, 2]
          (#[true, false, false, false].set 1 true (by decide)) (by rfl) with
    | mk o v =>
      rw [hm] at heq; dsimp only at heq; subst heq; rfl
  have hstep1 :
      ∀ hvis,
        (checkSplitOwnerWF nodes 3 c [0] #[false, false, false, false] hvis).1 = some 2 := by
    intro hvis
    rw [checkSplitOwnerWF.eq_def]
    dsimp only [nodes, c]
    have hlt :
        0 < (#[⟨false, none, [1]⟩, ⟨false, none, [0, 2]⟩,
               ⟨true, none, []⟩, ⟨true, none, []⟩] : Array SplitNode).size := by
      decide
    have hns :
        ¬ ((0 == 3 || (#[false, false, false, false] : Array Bool)[0]'(by decide)) = true) := by
      decide
    have hrec :
        (!((#[⟨false, none, [1]⟩, ⟨false, none, [0, 2]⟩,
              ⟨true, none, []⟩, ⟨true, none, []⟩] : Array SplitNode)[0]'(by decide)).hasPts &&
         !((#[⟨false, none, [1]⟩, ⟨false, none, [0, 2]⟩,
              ⟨true, none, []⟩, ⟨true, none, []⟩] :
            Array SplitNode)[0]'(by decide)).splits.isEmpty) = true := rfl
    simp only [hlt, hns, hrec, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    have hsp :
        ((#[⟨false, none, [1]⟩, ⟨false, none, [0, 2]⟩,
            ⟨true, none, []⟩, ⟨true, none, []⟩] : Array SplitNode)[0]'hlt).splits = [1] := rfl
    rw [hsp]
    have heq :
        (checkSplitOwnerWF nodes 3 c [1]
          (#[false, false, false, false].set 0 true (by decide)) (by rfl)).1 = some 2 :=
      hstep2 (by rfl)
    cases hm :
        checkSplitOwnerWF nodes 3 c [1]
          (#[false, false, false, false].set 0 true (by decide)) (by rfl) with
    | mk o v =>
      rw [hm] at heq; dsimp only at heq; subst heq; rfl
  exact hstep1 rfl

end

end LeanQbe.T.Examples.Clipper2.Proofs
