/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.PrimalUpper`: Verified WP Proof for `bwen_primal_upper` (`<= std3`)

Verifies `bwen_primal_upper` (`bwen_checker.h:321-465`) with zero `sorry`:
1. Reusable per-row Rump residual accumulation invariant (`PrimalResRowState`,
   `primalResRowState_init`, `primalResRowState_step`, `primalResRowState_zero_eq`,
   `primalResRowState_rump_upper`, `primalResRowState_rump_lower`) and 4-way unrolled + tail
   column accumulation lemmas (`PrimalResOuterInv`, `PrimalResColInnerInv`) shared with
   `Solver/PrimalLower.lean`.
2. Pure box-feasibility, Rump fit-term, and block-regularizer upper-bound step lemmas.
3. Full FrameCalc WP theorem `bwen_primal_upper_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Fit-Term & Block-Penalty Upper-Bound Helpers -/

private theorem normBound_default (P : UnifiedProb) (β : RVec P.p) (g : Fin P.effNg) :
    let s := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1
    0 ≤ s ∧ rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) ≤ ratSq s := by
  dsimp only
  have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
    (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
  refine ⟨by grind, ?_⟩
  let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
  have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
  change a ≤ ratSq (a + 1); unfold ratSq; grind

private theorem primalResColInnerInv_step4_pk {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {rW aW pr0 pr1 pr2 pr3 pa0 pa1 pa2 pa3 : List (BitVec 64)}
    {x0 x1 x2 x3 bBit p0 p1 p2 p3 r0 r1 r2 r3 a0 a1 a2 a3 : BitVec 64}
    (hj : j < P.p) (hk3 : k + 3 < P.n)
    (hInv : PrimalResColInnerInv P β j nnz k rW aW)
    (hx0 : f64ValRat x0 = P.X ⟨k, by omega⟩ ⟨j, hj⟩)
    (hx1 : f64ValRat x1 = P.X ⟨k + 1, by omega⟩ ⟨j, hj⟩)
    (hx2 : f64ValRat x2 = P.X ⟨k + 2, by omega⟩ ⟨j, hj⟩)
    (hx3 : f64ValRat x3 = P.X ⟨k + 3, by omega⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hp0 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x0) (unpackFloat .d bBit)) p0)
    (hp1 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x1) (unpackFloat .d bBit)) p1)
    (hp2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2) (unpackFloat .d bBit)) p2)
    (hp3 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x3) (unpackFloat .d bBit)) p3)
    (hpr0 : pr0 = rW.set k r0) (hpr1 : pr1 = pr0.set (k + 1) r1)
    (hpr2 : pr2 = pr1.set (k + 2) r2) (hpr3 : pr3 = pr2.set (k + 3) r3)
    (hpa0 : pa0 = aW.set k a0) (hpa1 : pa1 = pa0.set (k + 1) a1)
    (hpa2 : pa2 = pa1.set (k + 2) a2) (hpa3 : pa3 = pa2.set (k + 3) a3)
    (hr0 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rW[k]'(by have := hInv.1; omega))) (unpackFloat .d p0)) r0)
    (hr1 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((rW.set k r0)[k + 1]'(by have := hInv.1; simp; omega)))
      (unpackFloat .d p1)) r1)
    (hr2 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((pr0.set (k + 1) r1)[k + 2]'(by have := hInv.1; simp [hpr0]; omega)))
      (unpackFloat .d p2)) r2)
    (hr3 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((pr1.set (k + 2) r2)[k + 3]'(by have := hInv.1; simp [hpr1, hpr0]; omega)))
      (unpackFloat .d p3)) r3)
    (ha0 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aW[k]'(by have := hInv.2.1; omega)))
      (unpackFloat .d (p0 &&& ivAbsMask))) a0)
    (ha1 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((aW.set k a0)[k + 1]'(by have := hInv.2.1; simp; omega)))
      (unpackFloat .d (p1 &&& ivAbsMask))) a1)
    (ha2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((pa0.set (k + 1) a1)[k + 2]'(by have := hInv.2.1; simp [hpa0]; omega)))
      (unpackFloat .d (p2 &&& ivAbsMask))) a2)
    (ha3 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((pa1.set (k + 2) a2)[k + 3]'(by have := hInv.2.1; simp [hpa1, hpa0]; omega)))
      (unpackFloat .d (p3 &&& ivAbsMask))) a3) :
    PrimalResColInnerInv P β j nnz (k + 4) pr3 pa3 := by
  have hrL := hInv.1; have haL := hInv.2.1
  subst hpr3 hpr2 hpr1 hpr0 hpa3 hpa2 hpa1 hpa0
  rw [getElem_eq_getD rW 0#64 (by omega) rfl] at hr0
  rw [List.getElem_set_ne (by omega), getElem_eq_getD rW 0#64 (by omega) rfl] at hr1
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    getElem_eq_getD rW 0#64 (by omega) rfl] at hr2
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    List.getElem_set_ne (by omega), getElem_eq_getD rW 0#64 (by omega) rfl] at hr3
  rw [getElem_eq_getD aW 0#64 (by omega) rfl] at ha0
  rw [List.getElem_set_ne (by omega), getElem_eq_getD aW 0#64 (by omega) rfl] at ha1
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    getElem_eq_getD aW 0#64 (by omega) rfl] at ha2
  rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
    List.getElem_set_ne (by omega), getElem_eq_getD aW 0#64 (by omega) rfl] at ha3
  exact primalResColInnerInv_step4 hj hk3 hInv hx0 hx1 hx2 hx3 hbVal
    hp0 hp1 hp2 hp3 hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3

private theorem primalCoordL1_pos {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {lpBit bjBit prod reg0 reg1 : BitVec 64}
    (hbPos : 0 < f64ValRat bjBit) (hbEq : f64ValRat bjBit = β c)
    (hlpEq : f64ValRat lpBit = P.lamPos c)
    (hprod : f64IsFinite prod = true → f64IsFinite lpBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat lpBit * f64ValRat bjBit ≤ f64ValRat prod)
    (hadd : f64IsFinite reg1 = true → f64IsFinite reg0 = true ∧ f64IsFinite prod = true ∧
      f64ValRat reg0 + f64ValRat prod ≤ f64ValRat reg1)
    (h1F : f64IsFinite reg1 = true) :
    f64IsFinite reg0 = true ∧
    f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) ≤
      f64ValRat reg1 := by
  obtain ⟨h0F, hpF, haddLe⟩ := hadd h1F
  obtain ⟨_, _, hpLe⟩ := hprod hpF
  rw [hlpEq, hbEq] at hpLe
  rw [hbEq] at hbPos
  refine ⟨h0F, ?_⟩
  unfold ratPosPart ratNegPart
  have h1 : 0 ≤ β c := by grind
  have h2 : ¬(β c ≤ 0) := by grind
  simp only [h1, h2, ↓reduceIte]; grind

private theorem primalCoordL1_neg {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {lnBit bjBit prod reg0 reg1 : BitVec 64}
    (hbNeg : f64ValRat bjBit < 0) (hbEq : f64ValRat bjBit = β c)
    (hlnEq : f64ValRat lnBit = P.lamNeg c)
    (hprod : f64IsFinite prod = true →
      f64IsFinite lnBit = true ∧ f64IsFinite (bjBit ^^^ 0x8000000000000000#64) = true ∧
      f64ValRat lnBit * f64ValRat (bjBit ^^^ 0x8000000000000000#64) ≤ f64ValRat prod)
    (hadd : f64IsFinite reg1 = true → f64IsFinite reg0 = true ∧ f64IsFinite prod = true ∧
      f64ValRat reg0 + f64ValRat prod ≤ f64ValRat reg1)
    (h1F : f64IsFinite reg1 = true) :
    f64IsFinite reg0 = true ∧
    f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) ≤
      f64ValRat reg1 := by
  obtain ⟨h0F, hpF, haddLe⟩ := hadd h1F
  obtain ⟨_, _, hpLe⟩ := hprod hpF
  rw [f64ValRat_neg, hlnEq, hbEq] at hpLe
  rw [hbEq] at hbNeg
  refine ⟨h0F, ?_⟩
  unfold ratPosPart ratNegPart
  have h1 : ¬(0 ≤ β c) := by grind
  have h2 : β c ≤ 0 := by grind
  simp only [h1, h2, ↓reduceIte]; grind

private theorem primalCoordL1_zero {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    (hp0 : 0 < β c → P.lamPos c = 0) (hn0 : β c < 0 → P.lamNeg c = 0) :
    P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c) = 0 := by
  unfold ratPosPart ratNegPart
  by_cases hgt : 0 < β c
  · have h1 : 0 ≤ β c := by grind
    have h2 : ¬(β c ≤ 0) := by grind
    simp only [h1, h2, ↓reduceIte, hp0 hgt]; grind
  · by_cases hlt : β c < 0
    · have h1 : ¬(0 ≤ β c) := by grind
      have h2 : β c ≤ 0 := by grind
      simp only [h1, h2, ↓reduceIte, hn0 hlt]; grind
    · have h0 : β c = 0 := by grind
      simp [h0]; grind

private theorem primalCoordRho_pos {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {rhoBit bjBit b2 rb2 halfRb2 reg1 reg2 : BitVec 64}
    (hbEq : f64ValRat bjBit = β c) (hrhoEq : f64ValRat rhoBit = P.rho c)
    (hb2 : f64IsFinite b2 = true → f64IsFinite bjBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat bjBit * f64ValRat bjBit ≤ f64ValRat b2)
    (hrb2 : f64IsFinite rb2 = true → f64IsFinite rhoBit = true ∧ f64IsFinite b2 = true ∧
      f64ValRat rhoBit * f64ValRat b2 ≤ f64ValRat rb2)
    (hhalf : f64IsFinite halfRb2 = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite rb2 = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat rb2 ≤ f64ValRat halfRb2)
    (hadd : f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧ f64IsFinite halfRb2 = true ∧
      f64ValRat reg1 + f64ValRat halfRb2 ≤ f64ValRat reg2)
    (h2F : f64IsFinite reg2 = true) :
    f64IsFinite reg1 = true ∧
    f64ValRat reg1 + (P.rho c / 2) * ratSq (β c) ≤ f64ValRat reg2 := by
  obtain ⟨h1F, hhrF, haddLe⟩ := hadd h2F
  obtain ⟨_, hrbF, hhalfLe⟩ := hhalf hhrF
  obtain ⟨_, hb2F, hrbLe⟩ := hrb2 hrbF
  obtain ⟨_, _, hb2Le⟩ := hb2 hb2F
  rw [f64ValRat_half] at hhalfLe
  rw [hrhoEq] at hrbLe
  rw [hbEq] at hb2Le
  have h1 := Rat.mul_le_mul_of_nonneg_left hb2Le (P.hrho c)
  have hhalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left (show P.rho c * (β c * β c) ≤ f64ValRat rb2 by grind)
    hhalfNN
  refine ⟨h1F, ?_⟩
  unfold ratSq; grind

private theorem primalGroupBlock_elitist {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {gwBit l1Hi l1Sq gwL1Sq halfGw regStart regMid regAfter : BitVec 64}
    (hkind : P.gKind gF = .elitist) (hgwEq : f64ValRat gwBit = P.gWeight gF)
    (hBase : f64IsFinite regMid = true →
      f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) ≤
        f64ValRat regMid)
    (hl1 : f64IsFinite l1Hi = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) ≤ f64ValRat l1Hi)
    (hl1Sq : f64IsFinite l1Sq = true → f64IsFinite l1Hi = true ∧ f64IsFinite l1Hi = true ∧
      f64ValRat l1Hi * f64ValRat l1Hi ≤ f64ValRat l1Sq)
    (hgwSq : f64IsFinite gwL1Sq = true → f64IsFinite gwBit = true ∧ f64IsFinite l1Sq = true ∧
      f64ValRat gwBit * f64ValRat l1Sq ≤ f64ValRat gwL1Sq)
    (hhalf : f64IsFinite halfGw = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite gwL1Sq = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat gwL1Sq ≤ f64ValRat halfGw)
    (hadd : f64IsFinite regAfter = true → f64IsFinite regMid = true ∧ f64IsFinite halfGw = true ∧
      f64ValRat regMid + f64ValRat halfGw ≤ f64ValRat regAfter)
    (hAfterF : f64IsFinite regAfter = true) :
    f64IsFinite regStart = true ∧
    ∃ s_g : Rat, 0 ≤ s_g ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat regStart + P.blockPen gF β s_g ≤ f64ValRat regAfter := by
  obtain ⟨hMidF, hHalfF, haddLe⟩ := hadd hAfterF
  obtain ⟨_, hGwSqF, hhalfLe⟩ := hhalf hHalfF
  obtain ⟨_, hL1SqF, hgwLe⟩ := hgwSq hGwSqF
  obtain ⟨hL1F, _, hl1SqLe⟩ := hl1Sq hL1SqF
  obtain ⟨hStartF, hBaseLe⟩ := hBase hMidF
  have hl1Le := hl1 hL1F
  have hl1NN : 0 ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) :=
    rangeSum_nonneg fun c _ _ => rat_abs_nonneg (β c)
  have hSqLe : ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) ≤ f64ValRat l1Sq := by
    have h1 := rat_sq_le_sq_of_abs_le (a := rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs))
      (b := f64ValRat l1Hi)
      (by rw [rat_abs_eq, rat_abs_eq]; simp [hl1NN, show 0 ≤ f64ValRat l1Hi by grind]; exact hl1Le)
    unfold ratSq at h1 ⊢; grind
  rw [hgwEq] at hgwLe; rw [f64ValRat_half] at hhalfLe
  have h1 := Rat.mul_le_mul_of_nonneg_left hSqLe (P.hgWeight gF)
  have hhalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (show P.gWeight gF * ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) ≤
      f64ValRat gwL1Sq by grind) hhalfNN
  obtain ⟨hs0, hsSq⟩ := normBound_default P β gF
  refine ⟨hStartF, _, hs0, hsSq, ?_⟩
  unfold UnifiedProb.blockPen; rw [hkind]; grind

private theorem primalGroupBlock_sgl {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {gwBit l2sqHi sqBit gwSq regStart regMid regAfter : BitVec 64}
    (hkind : P.gKind gF = .groupSgl) (hgwEq : f64ValRat gwBit = P.gWeight gF)
    (hBase : f64IsFinite regMid = true →
      f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) ≤
        f64ValRat regMid)
    (hl2 : f64IsFinite l2sqHi = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ f64ValRat l2sqHi)
    (hsq : f64IsFinite sqBit = true → f64IsFinite l2sqHi = true ∧ 0 ≤ f64ValRat l2sqHi ∧
      0 ≤ f64ValRat sqBit ∧ f64ValRat l2sqHi ≤ ratSq (f64ValRat sqBit))
    (hgw : f64IsFinite gwSq = true → f64IsFinite gwBit = true ∧ f64IsFinite sqBit = true ∧
      f64ValRat gwBit * f64ValRat sqBit ≤ f64ValRat gwSq)
    (hadd : f64IsFinite regAfter = true → f64IsFinite regMid = true ∧ f64IsFinite gwSq = true ∧
      f64ValRat regMid + f64ValRat gwSq ≤ f64ValRat regAfter)
    (hAfterF : f64IsFinite regAfter = true) :
    f64IsFinite regStart = true ∧
    ∃ s_g : Rat, 0 ≤ s_g ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat regStart + P.blockPen gF β s_g ≤ f64ValRat regAfter := by
  obtain ⟨hMidF, hGwF, haddLe⟩ := hadd hAfterF
  obtain ⟨_, hSqF, hgwLe⟩ := hgw hGwF
  obtain ⟨hL2F, _, hSqNN, hL2Sq⟩ := hsq hSqF
  obtain ⟨hStartF, hBaseLe⟩ := hBase hMidF
  have hl2Le := hl2 hL2F
  rw [hgwEq] at hgwLe
  refine ⟨hStartF, f64ValRat sqBit, hSqNN, by grind, ?_⟩
  unfold UnifiedProb.blockPen; rw [hkind]; grind

private theorem primalGroupBlock_none {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {regStart regMid : BitVec 64}
    (hNone : P.gKind gF = .bwen ∨ P.gWeight gF = 0)
    (hBase : f64IsFinite regMid = true →
      f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) ≤
        f64ValRat regMid)
    (hMidF : f64IsFinite regMid = true) :
    f64IsFinite regStart = true ∧
    ∃ s_g : Rat, 0 ≤ s_g ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat regStart + P.blockPen gF β s_g ≤ f64ValRat regMid := by
  obtain ⟨hStartF, hBaseLe⟩ := hBase hMidF
  obtain ⟨hs0, hsSq⟩ := normBound_default P β gF
  refine ⟨hStartF, _, hs0, hsSq, ?_⟩
  unfold UnifiedProb.blockPen
  rcases hNone with hk | hw
  · rw [hk]; exact hBaseLe
  · cases P.gKind gF <;> simp only [hw] <;> grind

private theorem fcmp_gt_zero_false_of_nonneg {w : BitVec 64} {v : Rat}
    (hF : f64IsFinite w = true) (hV : f64ValRat w = v) (hNN : 0 ≤ v)
    (hcf : fcmpLeaf .gt .d w 0#64 = false) : v = 0 := by
  by_cases h0 : v = 0
  · exact h0
  · exfalso
    have hpos : 0 < f64ValRat w := by rw [hV]; grind
    exact Bool.false_ne_true (hcf.symm.trans ((fcmpLeaf_gt_zero_iff hF).mpr hpos))

private theorem primalFit_finish {P : UnifiedProb} {β : RVec P.p} {r2_hi fit_hi : BitVec 64}
    (hr2Inv : f64IsFinite r2_hi = true →
      rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi)
    (hfitHi : f64IsFinite fit_hi = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite r2_hi = true ∧
      f64ValRat 0x3FE0000000000000#64 * f64ValRat r2_hi ≤ f64ValRat fit_hi)
    (hfitF : f64IsFinite fit_hi = true) :
    (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi := by
  obtain ⟨_, hr2F, hmulLe⟩ := hfitHi hfitF
  have hr2Bd := hr2Inv hr2F
  rw [rangeSum_full] at hr2Bd
  rw [f64ValRat_half] at hmulLe
  unfold normSq; grind

private theorem primalL1_acc_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {bjBit l1Old l1New : BitVec 64}
    (hbjV : f64ValRat bjBit = β ⟨j, hj⟩)
    (hPrev : f64IsFinite l1Old = true → rangeSum g0 j (fun c => (β c).abs) ≤ f64ValRat l1Old)
    (hadd : f64IsFinite l1New = true →
      f64IsFinite l1Old = true ∧ f64IsFinite (bjBit &&& 0x7FFFFFFFFFFFFFFF#64) = true ∧
      f64ValRat l1Old + f64ValRat (bjBit &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat l1New)
    (hNewF : f64IsFinite l1New = true) :
    rangeSum g0 (j + 1) (fun c => (β c).abs) ≤ f64ValRat l1New := by
  obtain ⟨hOldF, _, haddLe⟩ := hadd hNewF
  have hp := hPrev hOldF
  rw [f64ValRat_fabs, hbjV] at haddLe
  rw [rangeSum_step hg0 hj]; grind

private theorem primalL2_acc_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {bjBit l2Old b2 l2New : BitVec 64}
    (hbjV : f64ValRat bjBit = β ⟨j, hj⟩)
    (hPrev : f64IsFinite l2Old = true → rangeSum g0 j (fun c => ratSq (β c)) ≤ f64ValRat l2Old)
    (hb2 : f64IsFinite b2 = true → f64IsFinite bjBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat bjBit * f64ValRat bjBit ≤ f64ValRat b2)
    (hadd : f64IsFinite l2New = true → f64IsFinite l2Old = true ∧ f64IsFinite b2 = true ∧
      f64ValRat l2Old + f64ValRat b2 ≤ f64ValRat l2New)
    (hNewF : f64IsFinite l2New = true) :
    rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2New := by
  obtain ⟨hOldF, hb2F, haddLe⟩ := hadd hNewF
  obtain ⟨_, _, hb2Le⟩ := hb2 hb2F
  have hp := hPrev hOldF
  rw [hbjV] at hb2Le
  have hb2Le' : ratSq (β ⟨j, hj⟩) ≤ f64ValRat b2 := hb2Le
  rw [rangeSum_step hg0 hj]; grind

private theorem primalLoop5a_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {regStart regC reg1 reg2 : BitVec 64}
    (hregC : f64IsFinite regC = true → f64IsFinite regStart = true ∧
      f64ValRat regStart + rangeSum g0 j (fun c => P.penCoord c (β c)) ≤ f64ValRat regC)
    (hreg1 : f64IsFinite reg1 = true → f64IsFinite regC = true ∧
      f64ValRat regC + (P.lamPos ⟨j, hj⟩ * ratPosPart (β ⟨j, hj⟩) +
        P.lamNeg ⟨j, hj⟩ * ratNegPart (β ⟨j, hj⟩)) ≤ f64ValRat reg1)
    (hreg2 : f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧
      f64ValRat reg1 + (P.rho ⟨j, hj⟩ / 2) * ratSq (β ⟨j, hj⟩) ≤ f64ValRat reg2)
    (h2F : f64IsFinite reg2 = true) :
    f64IsFinite regStart = true ∧
    f64ValRat regStart + rangeSum g0 (j + 1) (fun c => P.penCoord c (β c)) ≤ f64ValRat reg2 := by
  obtain ⟨h1F, hle2⟩ := hreg2 h2F
  obtain ⟨hCF, hle1⟩ := hreg1 h1F
  obtain ⟨hSF, hle0⟩ := hregC hCF
  rw [rangeSum_step hg0 hj]
  have hpen : P.penCoord ⟨j, hj⟩ (β ⟨j, hj⟩) =
      P.lamPos ⟨j, hj⟩ * ratPosPart (β ⟨j, hj⟩) + P.lamNeg ⟨j, hj⟩ * ratNegPart (β ⟨j, hj⟩) +
      (P.rho ⟨j, hj⟩ / 2) * ratSq (β ⟨j, hj⟩) := rfl
  rw [hpen]; exact ⟨hSF, by grind⟩

private theorem primalLoop5_step {P : UnifiedProb} {β : RVec P.p} {g : Nat} (hg : g < P.effNg)
    {reg_hi regAfter : BitVec 64}
    (hregInv : f64IsFinite reg_hi = true →
      ∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g →
          0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sβ k) else 0) ≤
          f64ValRat reg_hi)
    (hBlk : f64IsFinite regAfter = true →
      f64IsFinite reg_hi = true ∧
      ∃ s_g : Rat, 0 ≤ s_g ∧
        rangeSum (P.g0 ⟨g, hg⟩) (P.g1 ⟨g, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
        f64ValRat reg_hi + P.blockPen ⟨g, hg⟩ β s_g ≤ f64ValRat regAfter)
    (hAF : f64IsFinite regAfter = true) :
    ∃ sβ' : Fin P.effNg → Rat,
      (∀ k : Fin P.effNg, k.val < g + 1 →
        0 ≤ sβ' k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ' k)) ∧
      finSum (fun k : Fin P.effNg => if k.val < g + 1 then P.blockPen k β (sβ' k) else 0) ≤
        f64ValRat regAfter := by
  obtain ⟨hRegF, s_g, hs0, hsSq, hBlkLe⟩ := hBlk hAF
  obtain ⟨sβ, hsPrev, hSumPrev⟩ := hregInv hRegF
  let sβ' : Fin P.effNg → Rat := fun k => if k.val = g then s_g else sβ k
  refine ⟨sβ', fun k hk => ?_, ?_⟩
  · dsimp only [sβ']
    by_cases hkg : k.val = g
    · have hkEq : k = ⟨g, hg⟩ := Fin.ext hkg; subst hkEq
      simp only [↓reduceIte]; exact ⟨hs0, hsSq⟩
    · simp only [hkg, ↓reduceIte]; exact hsPrev k (by omega)
  · rw [finSum_prefix_step_congr g hg (fun k => P.blockPen k β (sβ k))
      (fun k => P.blockPen k β (sβ' k))
      (fun k hk => by
        dsimp only [sβ']
        have hne : k.val ≠ g := by omega
        simp only [hne, ↓reduceIte])]
    have hSelf : sβ' ⟨g, hg⟩ = s_g := by dsimp only [sβ']; simp
    rw [hSelf]; grind

private theorem primalFinal_obj {P : UnifiedProb} {β : RVec P.p} {fit_hi reg_hi pHi : BitVec 64}
    (hFitBd : f64IsFinite fit_hi = true → (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi)
    (hregInv : f64IsFinite reg_hi = true →
      ∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < P.effNg →
          0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < P.effNg then P.blockPen k β (sβ k) else 0) ≤
          f64ValRat reg_hi)
    (hpHi : f64IsFinite pHi = true → f64IsFinite fit_hi = true ∧ f64IsFinite reg_hi = true ∧
      f64ValRat fit_hi + f64ValRat reg_hi ≤ f64ValRat pHi)
    (hpHiF : f64IsFinite pHi = true) :
    ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi := by
  obtain ⟨hfitF, hregF, haddLe⟩ := hpHi hpHiF
  have hFitLe := hFitBd hfitF
  obtain ⟨sβ, hsAll, hRegLe⟩ := hregInv hregF
  have hFull : finSum (fun k : Fin P.effNg =>
      if k.val < P.effNg then P.blockPen k β (sβ k) else 0) =
      finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) :=
    finSum_congr fun k => by simp [k.isLt]
  rw [hFull] at hRegLe
  exact ⟨sβ, fun k => hsAll k k.isLt, by unfold UnifiedProb.unifiedObj; grind⟩

private theorem primalCoordRho_zero_of_ne {bjBit : BitVec 64} {v rho : Rat}
    (hbF : f64IsFinite bjBit = true) (hbV : f64ValRat bjBit = v)
    (hcf : fcmpLeaf .ne .d bjBit 0#64 = false) : (rho / 2) * ratSq v = 0 := by
  have hv0 : v = 0 := by
    by_cases h0 : v = 0
    · exact h0
    · exfalso; exact Bool.false_ne_true (hcf.symm.trans ((fcmpLeaf_ne_zero_iff hbF).mpr (hbV ▸ h0)))
  rw [hv0]; unfold ratSq; grind

private theorem primalCoordRho_zero_of_rho0 {v rho : Rat} (h : rho = 0) :
    (rho / 2) * ratSq v = 0 := by
  rw [h]; grind

private theorem primalGroupBlock_none_of_not_el {P : UnifiedProb} (gF : Fin P.effNg)
    {kd : BitVec 32} {gw : BitVec 64}
    (hgwV : f64ValRat gw = P.gWeight gF)
    (hBwOf : kd ≠ 1#32 → kd ≠ 2#32 → P.gKind gF = .bwen)
    (hNotEl : ¬(kd = 1#32 ∧ 0 < f64ValRat gw)) (hNot2 : kd ≠ 2#32) :
    P.gKind gF = .bwen ∨ P.gWeight gF = 0 := by
  by_cases h1 : kd = 1#32
  · right
    have hle : f64ValRat gw ≤ 0 := by
      by_cases hp : 0 < f64ValRat gw
      · exact absurd ⟨h1, hp⟩ hNotEl
      · grind
    have := P.hgWeight gF; grind
  · left; exact hBwOf h1 hNot2

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) & Sliced WP Phases -/

private c0_subexpr! puResSub from bwen_primal_upper_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

private c0_subexpr! puFitSub from puResSub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! puRegSub from puFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_jnz, jnzT, to_group, body 0]

private c0_subexpr! puGrpInnerSub from puRegSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! puColTier1Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT]

private c0_subexpr! puColTier2Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! puColTier3Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private theorem lane_splatV4 (x : BitVec 64) (l : Fin 4) :
    lane 2 (((x, x), (x, x)) : Val (Ty.vec 2 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hl => omega

private theorem lane_splatV8 (x : BitVec 64) (l : Fin 8) :
    lane 3 ((((x, x), (x, x)), ((x, x), (x, x))) : Val (Ty.vec 3 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => omega

private theorem primalResColInnerInv_stepVec {d : Nat} {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {xjWs rW aW : List (BitVec 64)} {bBit : BitVec 64}
    {vbj vp vr' va' : Val (Ty.vec d f64)}
    (hj : j < P.p) (hk : k + 2 ^ d ≤ P.n) (hxjL : xjWs.length = P.n)
    (hCol : PrimalResColInnerInv P β j nnz k rW aW)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hvbj : ∀ l : Fin (2 ^ d), lane d vbj l.val = bBit)
    (hpRel : vecFloatRel2 UnpackedFloat.mul d
      (vecF64OfList d ((xjWs.drop k).take (2 ^ d))) vbj vp)
    (hrRel : vecFloatRel2 UnpackedFloat.sub d
      (vecF64OfList d ((rW.drop k).take (2 ^ d))) vp vr')
    (haRel : vecFloatRel2 UnpackedFloat.add d
      (vecF64OfList d ((aW.drop k).take (2 ^ d)))
      (vecF64Map (· &&& 0x7FFFFFFFFFFFFFFF#64) d vp) va') :
    PrimalResColInnerInv P β j nnz (k + 2 ^ d)
      (rW.take k ++ vecF64ToList d vr' ++ rW.drop (k + 2 ^ d))
      (aW.take k ++ vecF64ToList d va' ++ aW.drop (k + 2 ^ d)) := by
  rcases hCol with ⟨hrL, haL, hrows⟩
  have hkle : k ≤ P.n := Nat.le_trans (Nat.le_add_right k (2 ^ d)) hk
  have hNewR : (rW.take k ++ vecF64ToList d vr' ++ rW.drop (k + 2 ^ d)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, hrL, Nat.min_eq_left hkle]; omega
  have hNewA : (aW.take k ++ vecF64ToList d va' ++ aW.drop (k + 2 ^ d)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, haL, Nat.min_eq_left hkle]; omega
  refine ⟨hNewR, hNewA, fun idx => ?_⟩
  rw [array64_splice_vecF64_getD (by omega) (by omega),
    array64_splice_vecF64_getD (by omega) (by omega)]
  by_cases hmid : k ≤ idx.val ∧ idx.val < k + 2 ^ d
  · simp only [hmid, and_self, ↓reduceIte]
    let l : Fin (2 ^ d) := ⟨idx.val - k, by omega⟩
    have hidxEq : k + l.val = idx.val := by dsimp [l]; omega
    have hprev := hrows idx
    have hnot : ¬(idx.val < k) := by omega
    simp only [hnot, ↓reduceIte] at hprev
    have hp := vecFloatRel2_lane UnpackedFloat.mul d _ vbj vp hpRel l.val
    have hr := vecFloatRel2_lane UnpackedFloat.sub d _ vp vr' hrRel l.val
    have ha := vecFloatRel2_lane UnpackedFloat.add d _ _ va' haRel l.val
    rw [lane_vecF64OfList_slice (by omega) l.isLt, hvbj l, hidxEq] at hp
    rw [lane_vecF64OfList_slice (by omega) l.isLt, hidxEq] at hr
    rw [lane_vecF64OfList_slice (by omega) l.isLt, vecF64Map_lane, hidxEq] at ha
    have hstep := primalResRowState_step hprev hp hr ha
    have hxEq : xjWs.getD idx.val 0#64 = xjWs[idx.val]'(by omega) :=
      (getElem_eq_getD xjWs 0#64 (by omega) rfl).symm
    rw [hxEq, hxjGet idx.val idx.isLt, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj,
      show P.y idx - (rangeSum 0 j (fun c => P.X idx c * β c) + P.X idx ⟨j, hj⟩ * β ⟨j, hj⟩) =
        P.y idx - rangeSum 0 j (fun c => P.X idx c * β c) - P.X idx ⟨j, hj⟩ * β ⟨j, hj⟩ by grind]
    exact hstep
  · simp only [hmid, ↓reduceIte]
    have hprev := hrows idx
    by_cases hlt : idx.val < k
    · have hlt2 : idx.val < k + 2 ^ d := Nat.lt_of_lt_of_le hlt (Nat.le_add_right k (2 ^ d))
      simp only [hlt, hlt2, ↓reduceIte] at hprev ⊢; exact hprev
    · have hnot2 : ¬(idx.val < k + 2 ^ d) := by omega
      simp only [hlt, hnot2, ↓reduceIte] at hprev ⊢; exact hprev

private def PuMem (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
      out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) m

private theorem pu_grp_inner_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr reg_hi g g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hgLt : g.toNat < P.effNg)
    (hg0Eq : g0.toNat = P.g0 ⟨g.toNat, hgLt⟩)
    (hg1Eq : g1.toNat = P.g1 ⟨g.toNat, hgLt⟩)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hgLt⟩)
    (hregInv : f64IsFinite reg_hi = true →
      ∃ sβ : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g.toNat →
          0 ≤ sβ k ∧
          rangeSum (P.g0 k) (P.g1 k)
            (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤
            ratSq (sβ k)) ∧
        finSum (fun k : Fin P.effNg =>
          if k.val < g.toNat then
            P.blockPen k (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) (sβ k)
          else 0) ≤ f64ValRat reg_hi)
    (ih5 : ∀ (xs : Tup Val [i64, f64, i64]),
      P.effNg - xs.2.2.1.toNat < P.effNg - g.toNat →
      (xs.2.2.1.toNat ≤ P.effNg ∧
        (f64IsFinite xs.2.1 = true →
          ∃ sβ : Fin P.effNg → Rat,
            (∀ k : Fin P.effNg, k.val < xs.2.2.1.toNat →
              0 ≤ sβ k ∧
              rangeSum (P.g0 k) (P.g1 k)
                (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤
                ratSq (sβ k)) ∧
            finSum (fun k : Fin P.effNg =>
              if k.val < xs.2.2.1.toNat then
                P.blockPen k (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) (sβ k)
              else 0) ≤ f64ValRat xs.2.1)) →
      J5 xs m3) :
    wp Γ Q X (puGrpInnerSub probPtr betaPtr (J5, ()) reg_hi g g0 g1 kd gw) m3 := by
  unfold puGrpInnerSub
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  rcases hVal with ⟨_, _, _, _, _, _, _, _, _, _, _,
    _, _, hlpL, hlnL, hrhoL, _, _, _, _, _, hC, _, _⟩
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPpLt64 : P.p < 2 ^ 64 := by omega
  have hEffLt64 : P.effNg < 2 ^ 64 := primal_effNg_lt64 P
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  dsimp only [PuMem] at hm4
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (j5a, regC, l1Hi, l2sqHi, ()) =>
      P.g0 gF ≤ j5a.toNat ∧ j5a.toNat ≤ P.g1 gF ∧
      (f64IsFinite regC = true →
        f64IsFinite reg_hi = true ∧
        f64ValRat reg_hi +
          rangeSum (P.g0 gF) j5a.toNat (fun c => P.penCoord c (β c)) ≤
          f64ValRat regC) ∧
      (kd = 1#32 ∧ 0 < f64ValRat gw → f64IsFinite l1Hi = true →
        rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) ≤
          f64ValRat l1Hi) ∧
      (kd = 2#32 ∧ 0 < f64ValRat gw → f64IsFinite l2sqHi = true →
        rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) ≤
          f64ValRat l2sqHi))
    (fun (j5a, _, _, _, ()) => P.g1 gF - j5a.toNat)
    (fun J5a hJ5a => ?_)
    (fun J5a (j5a, regC, l1Hi, l2sqHi, ()) hinv5a ih5a => ?_)
  · sym =>
      fsteps
      tactic =>
        refine ⟨by rw [hg0Eq]; exact Nat.le_refl _, by rw [hg0Eq]; exact Nat.le_of_lt hg01,
          fun hF => by rw [hg0Eq, rangeSum_empty]; exact ⟨hF, by grind⟩,
          fun _ _ => ?_, fun _ _ => ?_⟩
        · change rangeSum (P.g0 gF) g0.toNat _ ≤ f64ValRat 0#64
          rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
        · change rangeSum (P.g0 gF) g0.toNat _ ≤ f64ValRat 0#64
          rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
  rcases hinv5a with ⟨hj5aGe, hj5aLe, hregC, hl1C, hl2C⟩
  sym =>
    fsteps_nogrp
    · -- Loop 5a body: Join A (`l1`), Join B (`rho`), Join C (`l1/l2sq`)
      ftactic =>
        have hj5aLt : j5a.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
        have hj5aP : j5a.toNat < P.p := Nat.lt_of_lt_of_le hj5aLt hg1p
        let cF : Fin P.p := ⟨j5a.toNat, hj5aP⟩
        have hgb : betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP) =
            betaWs.getD j5a.toNat 0#64 :=
          getElem_eq_getD betaWs 0#64 (hbetaL.symm ▸ hj5aP) rfl
        have hbjF : f64IsFinite (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) = true := by
          rw [hgb]; exact hBetaFin cF
        have hbjV : f64ValRat (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) = β cF := by
          rw [hgb]
        have hC_j := hC cF
        let P_reg1 (reg1 : BitVec 64) : Prop :=
          f64IsFinite reg1 = true → f64IsFinite regC = true ∧
            f64ValRat regC + (P.lamPos cF * ratPosPart (β cF) +
              P.lamNeg cF * ratNegPart (β cF)) ≤ f64ValRat reg1
        -- Join A: `lam_pos` / `lam_neg`
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
          (fun Jr1 hJr1 => ?_) (fun _ (reg1, ()) hreg1 => ?_)
        · refine wp_join0_same_eb (0 < β cF → P.lamPos cF = 0)
            (fun Je1 hJe1 => ?_) (fun _ hLp0 => ?_)
          · sym =>
              fsteps_nogrp
              · fcall hMulHi; rename_i prod hprod
                fcall hAddHi; rename_i reg1 hadd1
                fsteps
                tactic =>
                  have hlpV : f64ValRat (pb.lpWs[j5a.toNat]'(hlpL.symm ▸ hj5aP)) =
                      P.lamPos cF := by
                    rw [getElem_eq_getD pb.lpWs 0#64 (hlpL.symm ▸ hj5aP) rfl]
                    exact hC_j.2.1
                  have hbPos : 0 < f64ValRat (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) :=
                    (fcmpLeaf_gt_zero_iff hbjF).mp (by assumption)
                  exact primalCoordL1_pos cF hbPos hbjV hlpV hprod hadd1
              · tactic =>
                  intro _
                  have hglp := getElem_eq_getD pb.lpWs 0#64
                    (i := j5a.toNat) (j := j5a.toNat) (hlpL.symm ▸ hj5aP) rfl
                  exact fcmp_gt_zero_false_of_nonneg
                    (hglp.symm ▸ hC_j.1) (hglp.symm ▸ hC_j.2.1)
                    (P.hlamPos cF) (by assumption)
              · tactic =>
                  intro hgt; exfalso
                  have h1 := (fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ hgt)
                  have hcf : fcmpLeaf .gt .d (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP))
                      0#64 = false := by assumption
                  exact Bool.false_ne_true (hcf.symm.trans h1)
          peel_blocks
          refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
            (fun Jr1' hJr1' => ?_)
            (fun _ (reg1, ()) hreg1' => by peel_blocks; sym => fsteps; tactic => exact hreg1')
          sym =>
            fsteps_nogrp
            · fcall hMulHi; rename_i prod hprod
              fcall hAddHi; rename_i reg1 hadd1
              fsteps
              tactic =>
                have hlnV : f64ValRat (pb.lnWs[j5a.toNat]'(hlnL.symm ▸ hj5aP)) =
                    P.lamNeg cF := by
                  rw [getElem_eq_getD pb.lnWs 0#64 (hlnL.symm ▸ hj5aP) rfl]
                  exact hC_j.2.2.2.1
                have hbNeg : f64ValRat (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) < 0 :=
                  (fcmpLeaf_lt_zero_iff hbjF).mp (by assumption)
                exact primalCoordL1_neg cF hbNeg hbjV hlnV hprod hadd1
            · tactic =>
                intro hCF
                have hgln := getElem_eq_getD pb.lnWs 0#64
                  (i := j5a.toNat) (j := j5a.toNat) (hlnL.symm ▸ hj5aP) rfl
                have hLn0 : β cF < 0 → P.lamNeg cF = 0 := fun _ =>
                  fcmp_gt_zero_false_of_nonneg (hgln.symm ▸ hC_j.2.2.1)
                    (hgln.symm ▸ hC_j.2.2.2.1) (P.hlamNeg cF) (by assumption)
                rw [primalCoordL1_zero cF hLp0 hLn0, Rat.add_zero]
                exact ⟨hCF, Rat.le_refl⟩
            · tactic =>
                intro hCF
                have hLn0 : β cF < 0 → P.lamNeg cF = 0 := fun hlt => by
                  exfalso
                  have h1 := (fcmpLeaf_lt_zero_iff hbjF).mpr (hbjV.symm ▸ hlt)
                  have hcf : fcmpLeaf .lt .d (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP))
                      0#64 = false := by assumption
                  exact Bool.false_ne_true (hcf.symm.trans h1)
                rw [primalCoordL1_zero cF hLp0 hLn0, Rat.add_zero]
                exact ⟨hCF, Rat.le_refl⟩
        -- Join B: `rho[j] > 0.0 && bj != 0.0`
        peel_blocks
        refine wp_join_same_eb (ts := [f64])
          (fun xs => f64IsFinite xs.1 = true →
            f64IsFinite reg1 = true ∧
            f64ValRat reg1 + (P.rho cF / 2) * ratSq (β cF) ≤ f64ValRat xs.1)
          (fun Jr2 hJr2 => ?_) (fun _ (reg2, ()) hreg2 => ?_)
        · sym =>
            fsteps_nogrp
            · fcall hMulHi; rename_i b2 hb2
              fsteps_nogrp
              fcall hMulHi; rename_i rb2 hrb2
              fcall hMulHi; rename_i halfRb2 hhalfRb2
              fcall hAddHi; rename_i reg2 hadd2
              fsteps
              tactic =>
                have hrhoV : f64ValRat (pb.rhoWs[j5a.toNat]'(by omega)) = P.rho cF := by
                  rw [getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl]
                  exact hC_j.2.2.2.2.2.1
                exact primalCoordRho_pos cF hbjV hrhoV hb2 hrb2 hhalfRb2 hadd2
            · tactic =>
                intro h1F
                have hzero := primalCoordRho_zero_of_ne (rho := P.rho cF)
                  hbjF hbjV (by assumption)
                rw [hzero, Rat.add_zero]; exact ⟨h1F, Rat.le_refl⟩
            · tactic =>
                intro h1F
                have hgrh := getElem_eq_getD pb.rhoWs 0#64
                  (i := j5a.toNat) (j := j5a.toNat) (hrhoL.symm ▸ hj5aP) rfl
                have hrho0 := fcmp_gt_zero_false_of_nonneg
                  (hgrh.symm ▸ hC_j.2.2.2.2.1) (hgrh.symm ▸ hC_j.2.2.2.2.2.1)
                  (P.hrho cF) (by assumption)
                have hzero := primalCoordRho_zero_of_rho0 (v := β cF) hrho0
                rw [hzero, Rat.add_zero]; exact ⟨h1F, Rat.le_refl⟩
        -- Join C: `l1_hi` / `l2sq_hi`
        peel_blocks
        dsimp only at hreg2
        let P_grp (l1' l2sq' : BitVec 64) : Prop :=
          (kd = 1#32 ∧ 0 < f64ValRat gw → f64IsFinite l1' = true →
            rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) ≤ f64ValRat l1') ∧
          (kd = 2#32 ∧ 0 < f64ValRat gw → f64IsFinite l2sq' = true →
            rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2sq')
        refine wp_join_same_eb (ts := [f64, f64]) (fun xs => P_grp xs.1 xs.2.1)
          (fun Jc hJc => ?_) (fun _ (l1', l2sq', ()) ⟨hl1', hl2'⟩ => ?_)
        · refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
            (fun Je2 hJe2 => ?_) (fun _ hNotEl => ?_)
          · sym =>
              fsteps_nogrp
              · fcall hAddHi; rename_i l1New hl1New
                fsteps
                tactic =>
                  refine ⟨fun h1 hNewF =>
                    primalL1_acc_step hj5aGe hj5aP hbjV (hl1C h1) hl1New hNewF,
                    fun ⟨hkd2, _⟩ => ?_⟩
                  have hkd1 : kd = 1#32 := by assumption
                  rw [hkd1] at hkd2; cases hkd2
              · tactic =>
                  intro ⟨_, hgwPos⟩
                  have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr hgwPos
                  have hcf : fcmpLeaf .gt .d gw 0#64 = false := by assumption
                  exact Bool.false_ne_true (hcf.symm.trans h1)
              · tactic =>
                  intro ⟨hkd1, _⟩; exact absurd hkd1 (by assumption)
          peel_blocks
          refine wp_join_same_eb (ts := [f64]) (fun xs => P_grp l1Hi xs.1)
            (fun Jc' hJc' => ?_)
            (fun _ (l2sq', ()) hP => by peel_blocks; sym => fsteps)
          sym =>
            fsteps_nogrp
            · fcall hMulHi; rename_i b2 hb2
              fcall hAddHi; rename_i l2New hl2New
              fsteps
              tactic =>
                exact ⟨fun h => absurd h hNotEl, fun h2 hNewF =>
                  primalL2_acc_step hj5aGe hj5aP hbjV (hl2C h2) hb2 hl2New hNewF⟩
            · tactic =>
                refine ⟨fun h => absurd h hNotEl, fun ⟨_, hgwPos⟩ => ?_⟩
                exfalso
                have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr hgwPos
                have hcf : fcmpLeaf .gt .d gw 0#64 = false := by assumption
                exact Bool.false_ne_true (hcf.symm.trans h1)
            · tactic =>
                refine ⟨fun h => absurd h hNotEl, fun ⟨hkd2, _⟩ => ?_⟩
                exfalso; exact absurd hkd2 (by assumption)
        -- Re-enter Loop 5a with `(j5a + 1, reg2, l1', l2sq')`
        sym =>
          fsteps
          · tactic =>
              exact (bv64_measure_sub1 hj5aLt (Nat.lt_of_le_of_lt hg1p hPpLt64)).2.2
          · tactic =>
              obtain ⟨h1, h1Le, _⟩ := bv64_measure_sub1 hj5aLt (Nat.lt_of_le_of_lt hg1p hPpLt64)
              exact ⟨h1.symm ▸ Nat.le_succ_of_le hj5aGe, h1Le,
                fun h2F => h1.symm ▸ primalLoop5a_step hj5aGe hj5aP hregC hreg1 hreg2 h2F,
                h1.symm ▸ hl1', h1.symm ▸ hl2'⟩
    -- Exit Loop 5a (`j5a = g1`): group penalty!
    ftactic =>
      have hj5aNot : ¬j5a.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
      have hj5aEq : j5a.toNat = P.g1 gF := nat_eq_of_le_not_lt hj5aLe hj5aNot
      rw [hj5aEq] at hregC hl1C hl2C
      have ⟨hElIff, hSglIff, hBwOf⟩ := bwen_gkind_decode_cases hkdDec
      let P_blk (regAfter : BitVec 64) : Prop :=
        f64IsFinite regAfter = true →
          f64IsFinite reg_hi = true ∧
          ∃ s_g : Rat, 0 ≤ s_g ∧
            rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
            f64ValRat reg_hi + P.blockPen gF β s_g ≤ f64ValRat regAfter
      refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
        (fun Jb hJb => ?_) (fun _ (regAfter, ()) hBlk => ?_)
      · refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
          (fun Je hJe => ?_) (fun _ hNotEl => ?_)
        · sym =>
            fsteps_nogrp
            · fcall hMulHi; rename_i l1Sq hl1Sq
              fcall hMulHi; rename_i gwL1Sq hgwL1Sq
              fcall hMulHi; rename_i halfGw hhalfGw
              fcall hAddHi; rename_i regAfter haddA
              fsteps
              tactic =>
                have hkd1 : kd = 1#32 := by assumption
                have hgwPos : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp (by assumption)
                exact primalGroupBlock_elitist gF (hElIff.mp hkd1) hgwV
                  hregC (hl1C ⟨hkd1, hgwPos⟩) hl1Sq hgwL1Sq hhalfGw haddA
            · tactic =>
                intro ⟨_, hgwPos⟩
                have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr hgwPos
                have hcf : fcmpLeaf .gt .d gw 0#64 = false := by assumption
                exact Bool.false_ne_true (hcf.symm.trans h1)
            · tactic =>
                intro ⟨hkd1, _⟩; exact absurd hkd1 (by assumption)
        peel_blocks
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
          (fun Jb' hJb' => ?_)
          (fun _ (regAfter, ()) hBlk' => by peel_blocks; sym => fsteps; tactic => exact hBlk')
        sym =>
          fsteps_nogrp
          · fcall hSqrtHi; rename_i sqBit hsqBit
            fcall hMulHi; rename_i gwSq hgwSq
            fcall hAddHi; rename_i regAfter haddA
            fsteps
            tactic =>
              have hkd2 : kd = 2#32 := by assumption
              have hgwPos : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp (by assumption)
              exact primalGroupBlock_sgl gF (hSglIff.mp hkd2) hgwV
                hregC (hl2C ⟨hkd2, hgwPos⟩) hsqBit hgwSq haddA
          · tactic =>
              have hgw0 : P.gWeight gF = 0 :=
                fcmp_gt_zero_false_of_nonneg hgwF hgwV (P.hgWeight gF) (by assumption)
              exact primalGroupBlock_none gF (Or.inr hgw0) hregC
          · tactic =>
              exact primalGroupBlock_none gF
                (primalGroupBlock_none_of_not_el gF hgwV hBwOf hNotEl (by assumption)) hregC
      -- Re-enter Loop 5 with `(j5a, regAfter, g + 1)`
      sym =>
        fsteps
        · tactic => exact (bv64_measure_sub1 hgLt hEffLt64).2.2
        · tactic =>
            obtain ⟨hg1, hg1Le, _⟩ := bv64_measure_sub1 hgLt hEffLt64
            exact ⟨hg1Le, fun hAF => hg1.symm ▸ primalLoop5_step hgLt hregInv hBlk hAF⟩

private theorem pu_reg_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 r2_hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hr2Inv : f64IsFinite r2_hi = true →
      rangeSum 0 P.n (fun k => ratSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) k)) ≤
        f64ValRat r2_hi)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
          P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
      Q (true, ()) m') :
    wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) m3 := by
  unfold puRegSub
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hgL, _, _, _, hGpos, hGzero⟩
  have hEffLt64 : P.effNg < 2 ^ 64 := primal_effNg_lt64 P
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  sym =>
    fcall hMulHi; rename_i fit_hi hfitHi
    ftactic =>
      have hFitBd : f64IsFinite fit_hi = true → (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi :=
        primalFit_finish hr2Inv hfitHi
      -- Join for `ng = bwen_eff_n_groups(prob)`
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
        (fun Jng hJng => ?_) (fun _ (ng, ()) hngEq => ?_)
      · sym =>
          fsteps
          · tactic =>
              have h0 : ps.nGroups = 0#64 := by assumption
              have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
              simp only [hP0, beq_self_eq_true, ↓reduceIte]; rfl
          · tactic =>
              have hne : ps.nGroups ≠ 0#64 := by assumption
              have hPne : (P.ng == 0) = false :=
                beq_false_of_ne fun h => hne (BitVec.eq_of_toNat_eq (hPng.trans h))
              simp only [hPne, Bool.false_eq_true, ↓reduceIte]
              exact hPng
      -- Loop 5: `while (g < ng)` over blocks
      peel_blocks
      dsimp only at hngEq
      refine wp_loop_inv_same (ts := [i64, f64, i64])
        (fun (_, reg_hi, g, ()) => g.toNat ≤ P.effNg ∧
          (f64IsFinite reg_hi = true →
            ∃ sβ : Fin P.effNg → Rat,
              (∀ k : Fin P.effNg, k.val < g.toNat →
                0 ≤ sβ k ∧
                rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
              finSum (fun k : Fin P.effNg =>
                if k.val < g.toNat then P.blockPen k β (sβ k) else 0) ≤ f64ValRat reg_hi))
        (fun (_, _, g, ()) => P.effNg - g.toNat)
        (fun J5 hJ5 => ?_) (fun J5 (j5, reg_hi, g, ()) hinv5 ih5 => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨Nat.zero_le _, fun _ => ⟨fun _ => 0, fun _ h => by simp at h, ?_⟩⟩
            change finSum (fun k : Fin P.effNg =>
              if k.val < 0 then P.blockPen k β 0 else 0) ≤ f64ValRat 0#64
            rw [f64ValRat_zero, finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp),
              finSum_zero]
            exact Rat.le_refl
      rcases hinv5 with ⟨hgLe, hregInv⟩
      sym =>
        fsteps_nogrp
        · -- Loop 5 body (`g < ng`): 4 group getters + Loop 5a + block penalty
          ftactic =>
            have hgLt : g.toNat < P.effNg := by
              unfold UnifiedProb.effNg; rw [← hngEq]; assumption
            let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
            have hngPosIff : ps.nGroups ≠ 0#64 → 0 < P.ng := fun hne => by
              have : ps.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
              omega
            have hng0Iff : ps.nGroups = 0#64 → P.ng = 0 := fun h0 => by rw [← hPng, h0]; rfl
            have hEffLt : ps.nGroups ≠ 0#64 → g.toNat < P.ng := fun hne => by
              have hPngPos := hngPosIff hne
              have h := hgLt; unfold UnifiedProb.effNg at h
              have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
              simp only [hneB, Bool.false_eq_true, ↓reduceIte] at h; exact h
            -- Getter 1: `g0 = bwen_grp_start(prob, g)`
            refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
              (fun Jg0 hJg0 => ?_) (fun _ (g0, ()) hg0Eq => ?_)
            · by_cases hng0 : ps.nGroups = 0#64
              · sym =>
                  fsteps
                  tactic =>
                    have hP0 := hng0Iff hng0
                    have hg0Val : gF.val = 0 := by
                      have := gF.isLt; unfold UnifiedProb.effNg at this
                      simp only [hP0, beq_self_eq_true, ↓reduceIte] at this; omega
                    have hEq0 : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [hg0Val])
                    unfold UnifiedProb.g0; rw [hEq0, (hGzero hP0).1]; rfl
              · have hPngPos := hngPosIff hng0
                have ⟨hgpL, _, _⟩ := hgL hPngPos
                have hgLtNg := hEffLt hng0
                have hm4g := hm4u; clear hm4u; simp only [hng0, ↓reduceIte] at hm4g
                sym =>
                  fsteps
                  tactic =>
                    rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32
                      (i := g.toNat) (j := g.toNat) (by omega) rfl]
                    exact (hGpos hPngPos).1 gF.castSucc
            -- Getter 2: `g1 = bwen_grp_end(prob, g)`
            peel_blocks; dsimp only at hg0Eq
            refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
              (fun Jg1 hJg1 => ?_) (fun _ (g1, ()) hg1Eq => ?_)
            · by_cases hng0 : ps.nGroups = 0#64
              · sym =>
                  fsteps
                  tactic =>
                    have hP0 := hng0Iff hng0
                    have hg0Val : gF.val = 0 := by
                      have := gF.isLt; unfold UnifiedProb.effNg at this
                      simp only [hP0, beq_self_eq_true, ↓reduceIte] at this; omega
                    have hEqS : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                      apply Fin.ext; unfold UnifiedProb.effNg
                      simp only [Fin.val_succ, hg0Val, hP0, beq_self_eq_true, ↓reduceIte]
                    unfold UnifiedProb.g1; rw [hEqS, (hGzero hP0).2.1, hPp]
              · have hPngPos := hngPosIff hng0
                have ⟨hgpL, _, _⟩ := hgL hPngPos
                have hgLtNg := hEffLt hng0
                have hm4g := hm4u; clear hm4u; simp only [hng0, ↓reduceIte] at hm4g
                sym =>
                  fsteps
                  tactic =>
                    rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32
                      (i := g.toNat + 1) (j := g.toNat + 1) (by omega) rfl]
                    exact (hGpos hPngPos).1 gF.succ
            -- Getter 3: `kd = bwen_grp_kind(prob, g)`
            peel_blocks; dsimp only at hg1Eq
            refine wp_join_same_eb (ts := [i32])
              (fun xs => decodeBlockKind xs.1.toNat = some (P.gKind gF))
              (fun Jkd hJkd => ?_) (fun _ (kd, ()) hkdDec => ?_)
            · by_cases hng0 : ps.nGroups = 0#64
              · sym =>
                  fsteps
                  tactic =>
                    have hP0 := hng0Iff hng0
                    rw [((hGzero hP0).2.2 gF).1]; rfl
              · have hPngPos := hngPosIff hng0
                have ⟨_, hgkL, _⟩ := hgL hPngPos
                have hgLtNg := hEffLt hng0
                have hm4g := hm4u; clear hm4u; simp only [hng0, ↓reduceIte] at hm4g
                sym =>
                  fsteps
                  tactic =>
                    rw [getElem_eq_getD pb.gKindWs 0#32
                      (i := g.toNat) (j := g.toNat) (by omega) rfl]
                    exact ((hGpos hPngPos).2 gF).1
            -- Getter 4: `gw = bwen_grp_weight(prob, g)`
            peel_blocks; dsimp only at hkdDec
            refine wp_join_same_eb (ts := [f64])
              (fun xs => f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
              (fun Jgw hJgw => ?_) (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
            · by_cases hng0 : ps.nGroups = 0#64
              · sym =>
                  fsteps
                  tactic =>
                    have hP0 := hng0Iff hng0
                    refine ⟨f64IsFinite_zero, ?_⟩
                    change f64ValRat 0#64 = P.gWeight gF
                    rw [f64ValRat_zero, ((hGzero hP0).2.2 gF).2]
              · have hPngPos := hngPosIff hng0
                have ⟨_, _, hgwL⟩ := hgL hPngPos
                have hgLtNg := hEffLt hng0
                have hm4g := hm4u; clear hm4u; simp only [hng0, ↓reduceIte] at hm4g
                sym =>
                  fsteps
                  tactic =>
                    rw [getElem_eq_getD pb.gWws 0#64 (i := g.toNat) (j := g.toNat) (by omega) rfl]
                    exact ⟨((hGpos hPngPos).2 gF).2.1, ((hGpos hPngPos).2 gF).2.2⟩
            -- Loop 5a + group penalty
            peel_blocks; dsimp only at hgwF hgwV ⊢
            fsplit_wp (pu_grp_inner_wp hAddHi hMulHi hSqrtHi hVal0 hbetaL hBetaFin hm4
              hgLt hg0Eq hg1Eq hkdDec hgwF hgwV hregInv ih5)
        -- Exit Loop 5 (`g = ng`): `P_hi = f64_add_hi(fit_hi, reg_hi)`
        fcall hAddHi; rename_i pHi hpHi
        fsteps
        · tactic =>
            have hpHiF : f64IsFinite pHi = true :=
              (f64IsFinite_iff_expMask pHi).mpr (by assumption)
            have hgNot : ¬g.toNat < P.effNg := by
              unfold UnifiedProb.effNg; rw [← hngEq]; assumption
            have hgEq : g.toNat = P.effNg := nat_eq_of_le_not_lt hgLe hgNot
            rw [hgEq] at hregInv
            exact hRetTrue rWs3 aWs3 pHi _ hrL3 haL3 (by dsimp only [PuMem]; framecalc)
              ⟨hpHiF, hBetaFin, hBoxFeas, primalFinal_obj hFitBd hregInv hpHi hpHiF⟩
        · tactic =>
            dsimp only [ivPInfBits] at hRetFalse ⊢
            exact hRetFalse rWs3 aWs3 3#64 _ hrL3 haL3 (by dsimp only [PuMem]; framecalc)

private theorem puMem_split_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (cell64 (outPtr + 32#64) outS.tmp_lo ⋆ cell64 (outPtr + 40#64) outS.tmp_hi ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
                array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 betaPtr betaWs ⋆ R))) m := by
  have hm1 : (BwenCertOutMem outPtr outS ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 betaPtr betaWs ⋆ R)) m := by
    unfold PuMem at hm; unfold BwenCertOutMem BwenCertOutStruct.toWords
    exact sep_cast hm (by ac_rfl)
  rw [bwenCertOutMem_split_tmp] at hm1
  exact sep_cast hm1 (by ac_rfl)

private theorem puMem_join_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {lo' hi' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
                array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 betaPtr betaWs ⋆ R))) m) :
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
      { outS with tmp_lo := lo', tmp_hi := hi' } R m := by
  have hm1 : (BwenCertOutMem outPtr { outS with tmp_lo := lo', tmp_hi := hi' } ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 betaPtr betaWs ⋆ R)) m := by
    rw [← bwenCertOutMem_join_tmp outPtr outS lo' hi']
    exact sep_cast hm (by ac_rfl)
  unfold BwenCertOutMem BwenCertOutStruct.toWords at hm1
  unfold PuMem; exact sep_cast hm1 (by ac_rfl)

private theorem puMem_view_r_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 work2nPtr rWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 aPtr aWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩⟩

private theorem puMem_view_a_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 aPtr aWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩⟩

private theorem pu_normSq_dim {n n' : Nat} (heq : n' = n) (ws : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (ws.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (ws.getD i.val 0#64)) := by
  subst heq; rfl

private theorem pu_fit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 nnz : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hOutFull : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
      P.p nnz.toNat rWs3 aWs3)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
          P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
      Q (true, ()) m') :
    wp Γ Q X (puFitSub probPtr betaPtr work2nPtr outPtr ps.n aPtr j3 nnz) m3 := by
  unfold puFitSub
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPnLt64 : P.n < 2 ^ 64 := by omega
  have hnnzLeP : nnz.toNat ≤ P.p := hOutFull.2.1
  have hrL3 : rWs3.length = P.n := hOutFull.2.2.1
  have haL3 : aWs3.length = P.n := hOutFull.2.2.2.1
  have hnnzMax : nnz.toNat + 1 < 2 ^ 51 := by omega
  have hnfExact := uitofp64_exact_lt_2_53 P.n (by omega)
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  sym =>
    fsteps_nogrp
    fcall hMulHi; rename_i nuHi hnuHi
    fcall hSubLo; rename_i nDenLo hnDenLo
    fsteps_nogrp
    fstep
    ftactic =>
      have hNonfin1 : J () m3 := by
        apply hJ () m3
        sym =>
          fsteps
          tactic =>
            dsimp only [ivPInfBits] at hRetFalse ⊢
            exact hRetFalse rWs3 aWs3 out0 3#64 _ hrL3 haL3 (by dsimp only [PuMem]; framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        fcall hDivHi; rename_i nCoeffHi hnCoeffHi
        fsteps_nogrp
        fcall hMulHi; rename_i nEtaNum hnEtaNum
        fcall hDivHi; rename_i etaN hetaN
        fcall hSubLo; rename_i oneMcLo honeMcLo
        fsteps_nogrp
        fstep
        ftactic =>
          have hNonfin2 : J () m3 := by
            apply hJ () m3
            sym =>
              fsteps
              tactic =>
                dsimp only [ivPInfBits] at hRetFalse ⊢
                exact hRetFalse rWs3 aWs3 out0 3#64 _ hrL3 haL3 (by dsimp only [PuMem]; framecalc)
          clear hJ
          sym =>
            fsteps_nogrp
            fcall hDivHi; rename_i inv1mcHi hinv1mcHi
            fsteps_nogrp
            fstep
            ftactic =>
              have hNonfin3 : J () m3 := by
                apply hJ () m3
                sym =>
                  fsteps
                  tactic =>
                    dsimp only [ivPInfBits] at hRetFalse ⊢
                    exact hRetFalse rWs3 aWs3 out0 3#64 _ hrL3 haL3
                      (by dsimp only [PuMem]; framecalc)
              clear hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hnDenF : f64IsFinite nDenLo = true :=
                    (f64IsFinite_iff_expMask nDenLo).mpr (by assumption)
                  have hnDenPos : 0 < f64ValRat nDenLo :=
                    (fcmpLeaf_gt_zero_iff hnDenF).mp (by assumption)
                  have honeMcF : f64IsFinite oneMcLo = true :=
                    (f64IsFinite_iff_expMask oneMcLo).mpr (by assumption)
                  have honeMcPos : 0 < f64ValRat oneMcLo :=
                    (fcmpLeaf_gt_zero_iff honeMcF).mp (by assumption)
                  have hinvF : f64IsFinite inv1mcHi = true :=
                    (f64IsFinite_iff_expMask inv1mcHi).mpr (by assumption)
                  have hetaNF : f64IsFinite etaN = true :=
                    (f64IsFinite_iff_expMask etaN).mpr (by assumption)
                  have hNormCtx : PuNormCtx P.n etaN inv1mcHi := by
                    obtain ⟨_, hnuF, hnDenLe⟩ := hnDenLo hnDenF
                    obtain ⟨_, _, hnuLe⟩ := hnuHi hnuF
                    obtain ⟨_, _, honeMcLe⟩ := honeMcLo honeMcF
                    obtain ⟨_, _, _, hinvLe⟩ := hinv1mcHi hinvF
                    obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hetaN hetaNF
                    obtain ⟨_, _, hnEtaLe⟩ := hnEtaNum hnEtaF
                    obtain ⟨_, _, _, hnCoeffLe⟩ := hnCoeffHi (honeMcLo honeMcF).2.1
                    change f64ValRat (f64OfInt (ps.n.toNat : Int)) *
                      f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat nuHi at hnuLe
                    rw [hPn, hnfExact.2, f64ValRat_u64] at hnuLe
                    change f64ValRat nDenLo ≤ f64ValRat 0x3FF0000000000000#64 -
                      f64ValRat nuHi at hnDenLe
                    rw [f64ValRat_one] at hnDenLe
                    change f64ValRat oneMcLo ≤ f64ValRat 0x3FF0000000000000#64 -
                      f64ValRat nCoeffHi at honeMcLe
                    rw [f64ValRat_one] at honeMcLe
                    change f64ValRat 0x3FF0000000000000#64 / f64ValRat oneMcLo ≤
                      f64ValRat inv1mcHi at hinvLe
                    rw [f64ValRat_one] at hinvLe
                    change f64ValRat (f64OfInt (ps.n.toNat : Int)) * f64ValRat 1#64 ≤
                      f64ValRat nEtaNum at hnEtaLe
                    rw [hPn, hnfExact.2, f64ValRat_ivEta] at hnEtaLe
                    have hetaN' : ((P.n : Rat) * eta64) / f64ValRat nDenLo ≤ f64ValRat etaN := by
                      have hmul := Rat.mul_le_mul_of_nonneg_right
                        (show (P.n : Rat) * eta64 ≤ f64ValRat nEtaNum by
                          have hnn : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
                          have := Rat.mul_nonneg hnn (Rat.le_of_lt eta64_pos)
                          grind)
                        (rat_div_nonneg (a := (1 : Rat)) (by decide) hnDenPos)
                      have he1 : ((P.n : Rat) * eta64) * (1 / f64ValRat nDenLo) =
                          ((P.n : Rat) * eta64) / f64ValRat nDenLo := by grind
                      have he2 : f64ValRat nEtaNum * (1 / f64ValRat nDenLo) =
                          f64ValRat nEtaNum / f64ValRat nDenLo := by grind
                      grind
                    have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
                      Rat.le_trans (rat_div_nonneg (by decide) honeMcPos) hinvLe
                    exact ⟨nuHi, nDenLo, nCoeffHi, oneMcLo, hnuLe, hnDenLe, hnDenPos,
                      hnCoeffLe, hetaN', honeMcLe, honeMcPos, hinvLe, hinvNN⟩
                  -- Call 1: `iv_dot_and_norm_f64(r_hat, abs_hat, n, &out->tmp_lo, &out->tmp_hi)`
                  refine head_wp_call
                    (vs := (work2nPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                    (hDotNorm (work2nPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m3 _ X
                      ⟨rWs3, aWs3, out0.tmp_lo, out0.tmp_hi, _,
                      puMem_split_tmp hm4, fun _ hmR => puMem_view_r_a hmR,
                      by omega, by omega, by omega,
                      fun ok1 s1 r2Raw m4 hmDot1 hok1 => ?_⟩)
                  let out1 : BwenCertOutStruct := { out0 with tmp_lo := s1, tmp_hi := r2Raw }
                  have hm41 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3
                      out1 R m4 := puMem_join_tmp hmDot1
                  clear hmDot1 hm4 hm4u
                  have hm41u := hm41; dsimp only [PuMem] at hm41u
                  cases ok1
                  · sym =>
                      fsteps
                      tactic =>
                        dsimp only [ivPInfBits] at hRetFalse ⊢
                        exact hRetFalse rWs3 aWs3 out1 3#64 _ hrL3 haL3
                          (by dsimp only [PuMem]; framecalc)
                  obtain ⟨_, hr2RawF, _, hBothFin, _, hR2Bd⟩ := hok1 rfl
                  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
                  let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
                  have hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
                      (f64ValRat r2Raw - normSq rVec).abs ≤
                        (ratPow (1 + u64) d - 1) * normSq rVec + c_eta * eta64 := by
                    obtain ⟨d, c, hd, hc, hbd⟩ := hR2Bd
                    refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩
                    rwa [pu_normSq_dim hPn rWs3] at hbd
                  have hBothFin' : ∀ i : Fin P.n,
                      f64IsFinite (rWs3.getD i.val 0#64) = true ∧
                      f64IsFinite (aWs3.getD i.val 0#64) = true :=
                    fun i => hBothFin ⟨i.val, by omega⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      -- Join after `if (nnz == 0ULL) { ... } else { ... }` receiving `(r2_hi, ())`
                      refine wp_join_group (ts := [f64])
                        (fun (r2_hi, ()) mJoin =>
                          (f64IsFinite r2_hi = true →
                            rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi) ∧
                          ∃ outJ : BwenCertOutStruct,
                            PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3
                              outJ R mJoin)
                        (fun _ (r2_hi, ()) mJoin ⟨hr2Inv, outJ, hmJ⟩ => by
                          fsplit_wp (pu_reg_wp hAddHi hMulHi hSqrtHi hVal hbetaL hrL3 haL3
                            hBetaFin hBoxFeas hr2Inv hmJ
                            (fun rWs aWs errC m' hr ha hm =>
                              hRetFalse rWs aWs outJ errC m' hr ha hm)
                            (fun rWs aWs pHi m' hr ha hm hres =>
                              hRetTrue rWs aWs outJ pHi m' hr ha hm hres)))
                        (fun Jr2 hJr2 => ?_)
                      sym =>
                        fsteps_nogrp
                        · -- Branch `nnz == 0ULL`
                          ftactic =>
                            have hnnz0 : nnz.toNat = 0 := by
                              rw [show nnz = 0#64 from by assumption]; rfl
                            have hResEqR : ∀ i : Fin P.n, P.res β i = rVec i := fun i =>
                              (primalResRowState_zero_eq
                                (by
                                  have h := primalResRowState_at_full hOutFull i
                                  rwa [hnnz0] at h)
                                (hBothFin' i).1 (hBothFin' i).2).1.symm
                            refine wp_join_same_eb (ts := [.bool])
                              (fun xs => xs.1 = true → ∀ i : Fin P.n, rVec i = 0)
                              (fun Jez hJez => ?_) (fun _ (exactZero, ()) hEz => ?_)
                            · sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine wp_while_break_state (brkTs := [.bool, i64])
                                      (lpTs := [i64])
                                      (fun x => x)
                                      (fun (ez, _, ()) mB => mB = m4 ∧
                                        (ez = true → ∀ i : Fin P.n, rVec i = 0))
                                      (fun x => x)
                                      (fun (zi, ()) => P.n - zi.toNat)
                                      (fun (zi, ()) mL => mL = m4 ∧ zi.toNat ≤ P.n ∧
                                        ∀ i : Fin P.n, i.val < zi.toNat → rVec i = 0)
                                      (fun _ _ _ ⟨hmB, hB⟩ => by
                                        subst hmB; sym => fsteps; tactic => exact hB)
                                      (fun _ _ (zi, ()) mL _ ihz ⟨hmL, hziLe, hziInv⟩ => ?_)
                                      (fun _ _ _ _ => by
                                        sym =>
                                          fsteps
                                          tactic => exact ⟨rfl, Nat.zero_le _,
                                            fun _ h => by simp at h⟩)
                                    subst hmL
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => exact ⟨rfl, fun h => nomatch h⟩
                                      · tactic =>
                                          have hziLt : zi.toNat < P.n := by omega
                                          exact (bv64_measure_sub1 hziLt hPnLt64).2.2
                                      · tactic =>
                                          have hziLt : zi.toNat < P.n := by omega
                                          obtain ⟨hzi1, hzi1Le, _⟩ :=
                                            bv64_measure_sub1 hziLt hPnLt64
                                          refine ⟨rfl, hzi1Le, fun i hi => ?_⟩
                                          rw [hzi1] at hi
                                          by_cases hik : i.val = zi.toNat
                                          · have hgr : rWs3[zi.toNat]'(by omega) =
                                                rWs3.getD i.val 0#64 :=
                                              getElem_eq_getD rWs3 0#64 (by omega) hik.symm
                                            have hcf : fcmpLeaf .ne .d
                                                (rWs3[zi.toNat]'(by omega)) 0#64 = false := by
                                              assumption
                                            by_cases hv0 : rVec i = 0
                                            · exact hv0
                                            · exfalso
                                              have h1 := (fcmpLeaf_ne_zero_iff (hBothFin' i).1).mpr
                                                hv0
                                              rw [hgr] at hcf
                                              exact Bool.false_ne_true (hcf.symm.trans h1)
                                          · exact hziInv i (by omega)
                                      · tactic =>
                                          have hziNot : ¬zi.toNat < P.n := hPn ▸ (by assumption)
                                          have hziEq : zi.toNat = P.n :=
                                            nat_eq_of_le_not_lt hziLe hziNot
                                          exact ⟨rfl, fun _ i => hziInv i (by omega)⟩
                                · tactic => exact fun h => nomatch h
                            · peel_blocks
                              refine wp_join_same_eb (ts := [f64])
                                (fun xs => f64IsFinite xs.1 = true →
                                  rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat xs.1)
                                (fun Jr2z hJr2z => ?_)
                                (fun _ (r2Out, ()) hr2z => by
                                  peel_blocks; sym => fsteps; tactic => exact ⟨hr2z, out1, hm41⟩)
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hezT : exactZero = true := by assumption
                                    exact fun _ => primalFit_exactZero_bound (fun i => by
                                      rw [hResEqR i]; exact hEz hezT i)
                                · fcall hAddHi; rename_i sumR hsumR
                                  fcall hMulHi; rename_i r2Out hr2Out
                                  fsteps
                                  tactic =>
                                    intro hr2F
                                    obtain ⟨_, hsumF, hmulLe⟩ := hr2Out hr2F
                                    obtain ⟨_, _, hsumLe⟩ := hsumR hsumF
                                    have hbd := pu_normSq_le hNormCtx hR2Bd' hsumLe hmulLe
                                    rw [rangeSum_full]
                                    have hEq : finSum (fun k : Fin P.n => ratSq (P.res β k)) =
                                        normSq rVec :=
                                      finSum_congr fun k => by rw [hResEqR k]
                                    rw [hEq]; exact hbd
                        · -- Branch `nnz != 0ULL`
                          fcall hAddHi; rename_i sumR hsumR
                          fcall hMulHi; rename_i r2Base hr2Base
                          fsteps_nogrp
                          fcall hMulHi; rename_i kuHi hkuHi
                          fcall hMulHi; rename_i twoKuHi h2kuHi
                          fcall hSubLo; rename_i denomLo hdenLo
                          fsteps_nogrp
                          fstep
                          ftactic =>
                            have hNonfin4 : J () m4 := by
                              apply hJ () m4
                              sym =>
                                fsteps
                                tactic =>
                                  dsimp only [ivPInfBits] at hRetFalse ⊢
                                  exact hRetFalse rWs3 aWs3 out1 3#64 _ hrL3 haL3
                                    (by dsimp only [PuMem]; framecalc)
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              fcall hDivHi; rename_i coeffHi hcoeffHi
                              fsteps_nogrp
                              fcall hMulHi; rename_i etaTermHi hetaTermHi
                              fsteps_nogrp
                              ftactic =>
                                have hdenF : f64IsFinite denomLo = true :=
                                  (f64IsFinite_iff_expMask denomLo).mpr (by assumption)
                                have hdenPos : 0 < f64ValRat denomLo :=
                                  (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
                                have hCoeffs : PrimalRumpCoeffs nnz.toNat coeffHi etaTermHi := by
                                  obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
                                  obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
                                  obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
                                  have hkfExact := uitofp64_exact_lt_2_53 (nnz.toNat + 1) (by omega)
                                  have hnnzExact := uitofp64_exact_lt_2_53 nnz.toNat (by omega)
                                  change f64ValRat denomLo ≤
                                    f64ValRat 0x3FF0000000000000#64 - f64ValRat twoKuHi at hdenLe
                                  change f64ValRat 0x4000000000000000#64 * f64ValRat kuHi ≤
                                    f64ValRat twoKuHi at h2kuLe
                                  rw [f64ValRat_one] at hdenLe; rw [f64ValRat_two] at h2kuLe
                                  change f64ValRat (f64OfInt ((nnz.toNat + 1 : Nat) : Int)) *
                                    f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat kuHi at hkuLe
                                  rw [hkfExact.2, f64ValRat_u64] at hkuLe
                                  intro _
                                  refine ⟨kuHi, twoKuHi, denomLo, hdenPos, hkuLe, h2kuLe, hdenLe,
                                    fun hcF => (hcoeffHi hcF).2.2.2, fun heF => ?_⟩
                                  have heLe := (hetaTermHi heF).2.2
                                  change f64ValRat (f64OfInt (nnz.toNat : Int)) *
                                    f64ValRat 1#64 ≤ f64ValRat etaTermHi at heLe
                                  rw [hnnzExact.2, f64ValRat_ivEta] at heLe
                                  exact heLe
                                -- Call 2: `iv_dot_and_norm_f64(abs_hat, abs_hat, n, ...)`
                                refine head_wp_call
                                  (vs := (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                                  (hDotNorm (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())
                                    m4 _ X ⟨aWs3, aWs3, out1.tmp_lo, out1.tmp_hi, _,
                                    puMem_split_tmp hm41, fun _ hmR => puMem_view_a_a hmR,
                                    by omega, by omega, by omega,
                                    fun ok2 s2 a2Raw m5 hmDot2 hok2 => ?_⟩)
                                let out2 : BwenCertOutStruct :=
                                  { out1 with tmp_lo := s2, tmp_hi := a2Raw }
                                have hm5 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb
                                    betaWs rWs3 aWs3 out2 R m5 := puMem_join_tmp hmDot2
                                clear hmDot2 hm41 hm41u
                                have hm5u := hm5; dsimp only [PuMem] at hm5u
                                cases ok2
                                · sym =>
                                    fsteps
                                    tactic =>
                                      dsimp only [ivPInfBits] at hRetFalse ⊢
                                      exact hRetFalse rWs3 aWs3 out2 3#64 _ hrL3 haL3
                                        (by dsimp only [PuMem]; framecalc)
                                obtain ⟨_, _, _, _, _, hA2Bd⟩ := hok2 rfl
                                have hA2Bd' : ∃ d c_eta, d ≤ P.n ∧
                                    c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
                                    (f64ValRat a2Raw - normSq aVec).abs ≤
                                      (ratPow (1 + u64) d - 1) * normSq aVec + c_eta * eta64 := by
                                  obtain ⟨d, c, hd, hc, hbd⟩ := hA2Bd
                                  refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩
                                  rwa [pu_normSq_dim hPn aWs3] at hbd
                                sym =>
                                  fsteps_nogrp
                                  fcall hAddHi; rename_i sumA hsumA
                                  fcall hMulHi; rename_i a2Hi ha2Hi
                                  fcall hSqrtHi; rename_i rNormHi hrNormHi
                                  fcall hSqrtHi; rename_i aNormHi haNormHi
                                  fcall hSqrtHi; rename_i sqrtNHi hsqrtNHi
                                  fcall hMulHi; rename_i caNorm hcaNorm
                                  fcall hMulHi; rename_i snEta hsnEta
                                  fcall hAddHi; rename_i errNormHi herrNormHi
                                  fcall hMulHi; rename_i rErr hrErr
                                  fcall hMulHi; rename_i crossHi hcrossHi
                                  fcall hMulHi; rename_i err2Hi herr2Hi
                                  fcall hAddHi; rename_i ceSum hceSum
                                  fcall hAddHi; rename_i r2Fin hr2Fin
                                  fsteps
                                  tactic =>
                                    refine ⟨fun hr2FinF => ?_, out2, hm5⟩
                                    obtain ⟨hr2BaseF, hceF, hTotLe⟩ := hr2Fin hr2FinF
                                    obtain ⟨hcrossF, herr2F, hceLe⟩ := hceSum hceF
                                    obtain ⟨herrNormF, _, herr2Le⟩ := herr2Hi herr2F
                                    obtain ⟨_, hrErrF, hcrossLe⟩ := hcrossHi hcrossF
                                    obtain ⟨hrNormF, _, hrErrLe⟩ := hrErr hrErrF
                                    obtain ⟨hcaF, hsnF, herrNormLe⟩ := herrNormHi herrNormF
                                    obtain ⟨hcoeffF, haNormF, hcaLe⟩ := hcaNorm hcaF
                                    obtain ⟨hsqrtNF, hetaTermF, hsnLe⟩ := hsnEta hsnF
                                    obtain ⟨_, _, hrNorm0, hrNormSq⟩ := hrNormHi hrNormF
                                    obtain ⟨ha2HiF, _, haNorm0, haNormSq⟩ := haNormHi haNormF
                                    obtain ⟨_, _, hsqrtN0, hsqrtNSq⟩ := hsqrtNHi hsqrtNF
                                    obtain ⟨_, hsumRF, hr2BaseMul⟩ := hr2Base hr2BaseF
                                    obtain ⟨_, _, hsumRLe⟩ := hsumR hsumRF
                                    obtain ⟨_, hsumAF, ha2HiMul⟩ := ha2Hi ha2HiF
                                    obtain ⟨_, _, hsumALe⟩ := hsumA hsumAF
                                    have hr2BaseBd :=
                                      pu_normSq_le hNormCtx hR2Bd' hsumRLe hr2BaseMul
                                    have ha2HiBd := pu_normSq_le hNormCtx hA2Bd' hsumALe ha2HiMul
                                    have hnnzPos : 1 ≤ nnz.toNat := by
                                      have hne : nnz ≠ 0#64 := by assumption
                                      have : nnz.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
                                      omega
                                    have hRowAll : ∀ i : Fin P.n,
                                        0 ≤ aVec i ∧ 0 ≤ f64ValRat coeffHi ∧
                                        0 ≤ f64ValRat etaTermHi ∧
                                        (P.res β i).abs ≤ (rVec i).abs +
                                          (f64ValRat coeffHi * aVec i + f64ValRat etaTermHi) :=
                                      fun i => primalResRowState_rump_vec_err hnnzPos hnnzMax
                                        (primalResRowState_at_full hOutFull i) hCoeffs
                                        (hBothFin' i).1 (hBothFin' i).2 hcoeffF hetaTermF
                                    have h0i : Fin P.n := ⟨0, P.hn.1⟩
                                    have hc0 := (hRowAll h0i).2.1
                                    have ht0 := (hRowAll h0i).2.2.1
                                    have hsqrtNSq' : (P.n : Rat) ≤ ratSq (f64ValRat sqrtNHi) := by
                                      change f64ValRat (f64OfInt (ps.n.toNat : Int)) ≤ _ at hsqrtNSq
                                      rwa [hPn, hnfExact.2] at hsqrtNSq
                                    have hcross2 : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤
                                        f64ValRat crossHi := by
                                      change f64ValRat 0x4000000000000000#64 * f64ValRat rErr ≤
                                        f64ValRat crossHi at hcrossLe
                                      rw [f64ValRat_two] at hcrossLe; grind
                                    exact primalFit_vec_bound hr2BaseBd ha2HiBd hc0 ht0
                                      (fun i => ⟨(hRowAll i).1, (hRowAll i).2.2.2⟩)
                                      hrNorm0 hrNormSq haNorm0 haNormSq hsqrtN0 hsqrtNSq'
                                      (by grind) hcross2 herr2Le (by grind)

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
private theorem pu_col_tier1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (_hPnLt64 : P.n < 2 ^ 64) (hn256 : 256 ≤ P.n)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hCol0 : PrimalResColInnerInv P β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier1Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  unfold puColTier1Sub
  have hn16Eq : (n.toNat &&& 18446744073709551600) = P.n - P.n % 16 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8Eq : (n.toNat &&& 18446744073709551608) = P.n - P.n % 8 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  let n16 := P.n - P.n % 16
  let n8 := P.n - P.n % 8
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_mu (ts := [i64])
        (fun (k, ()) m3a =>
          k.toNat ≤ n16 ∧ k.toNat % 16 = 0 ∧
          ∃ rW aW : List (BitVec 64),
            PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
        (fun (k, ()) => n16 - k.toNat)
        (fun J3a hJ3a => by
          sym => fsteps; tactic => exact ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
        (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
      clear hmIn0
      rcases hinv3a with ⟨hkLe, hkMod16, rW, aW, hCol, hm3a⟩
      have hrWL : rW.length = P.n := hCol.1
      have haWL : aW.length = P.n := hCol.2.1
      have hkMul : k.toNat = 16 * (k.toNat / 16) := by omega
      have hn16Mul : (n.toNat &&& 18446744073709551600) = 16 * (P.n / 16) := by omega
      have hn16Bound : 16 * (P.n / 16) ≤ P.n := by omega
      sym =>
        fsteps_nogrp
        · tactic =>
            have hkLt : k.toNat < n16 := by omega
            have hk16 : (k + (16 : BitVec 64)).toNat = k.toNat + 16 :=
              bv64_add_toNat k 16 (by change k.toNat + 16 < 2 ^ 64; omega)
            rw [hk16]; omega
        · tactic =>
            rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ _ a0 ha0 _ pa0 hpa0 _ _
              p1 hp1 r1 hr1 _ pr1 hpr1 _ a1 ha1 _ pa1 hpa1 _ hmFin
            have hkLt : k.toNat < n16 := by omega
            have hk16 : (k + (16 : BitVec 64)).toNat = k.toNat + 16 :=
              bv64_add_toNat k 16 (by change k.toNat + 16 < 2 ^ 64; omega)
            have hS0 := primalResColInnerInv_stepVec (d := 3) hjLt3 (by omega) hxjWsL hCol
              hxjGet hgbj (lane_splatV8 bj) hp0 hr0 ha0
            rw [← hpr0, ← hpa0] at hS0
            rw [← hpr0] at hr1; rw [← hpa0] at ha1
            have hS1 := primalResColInnerInv_stepVec (d := 3) hjLt3 (by omega) hxjWsL hS0
              hxjGet hgbj (lane_splatV8 bj) hp1 hr1 ha1
            rw [← hpr1, ← hpa1] at hS1
            exact ⟨by omega, by omega, pr1, pa1,
              (show (k + 16#64).toNat = k.toNat + 8 + 8 by omega) ▸ hS1,
              sep_cast hmFin (by ac_rfl)⟩
        · ftactic =>
            refine wp_loop_inv_mu (ts := [i64])
              (fun (k, ()) m3b =>
                k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
                ∃ rW aW : List (BitVec 64),
                  PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
                  (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
              (fun (k, ()) => n8 - k.toNat)
              (fun J3b hJ3b => by
                sym => fsteps; tactic => exact ⟨by omega, by omega, rW, aW, hCol, hm3a⟩)
              (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
            clear hm3a
            rcases hinv3b with ⟨hkLe2, hkMod8, rW2, aW2, hCol2, hm3b⟩
            have hrW2L : rW2.length = P.n := hCol2.1
            have haW2L : aW2.length = P.n := hCol2.2.1
            have hkMul2 : k.toNat = 8 * (k.toNat / 8) := by omega
            have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (P.n / 8) := by omega
            have hn8Bound : 8 * (P.n / 8) ≤ P.n := by omega
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hkLt : k.toNat < n8 := by omega
                  have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
                    bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
                  rw [hk8]; omega
              · tactic =>
                  rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ a0 ha0 _ pa0 hpa0 _ hmFin
                  have hkLt : k.toNat < n8 := by omega
                  have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
                    bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
                  have hS0 := primalResColInnerInv_stepVec (d := 3) hjLt3 (by omega) hxjWsL hCol2
                    hxjGet hgbj (lane_splatV8 bj) hp0 hr0 ha0
                  rw [← hpr0, ← hpa0] at hS0
                  exact ⟨by omega, by omega, pr0, pa0, hk8.symm ▸ hS0, sep_cast hmFin (by ac_rfl)⟩
              · tactic =>
                  exact hJtail k rW2 aW2 m3b (by omega) hCol2 hm3b

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
private theorem pu_col_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (_hPnLt64 : P.n < 2 ^ 64) (hn128 : 128 ≤ P.n)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hCol0 : PrimalResColInnerInv P β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier2Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  unfold puColTier2Sub
  have hn8Eq : (n.toNat &&& 18446744073709551608) = P.n - P.n % 8 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4Eq : (n.toNat &&& 18446744073709551612) = P.n - P.n % 4 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n8 := P.n - P.n % 8
  let n4 := P.n - P.n % 4
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_mu (ts := [i64])
        (fun (k, ()) m3a =>
          k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
          ∃ rW aW : List (BitVec 64),
            PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
        (fun (k, ()) => n8 - k.toNat)
        (fun J3a hJ3a => by
          sym => fsteps; tactic => exact ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
        (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
      clear hmIn0
      rcases hinv3a with ⟨hkLe, hkMod8, rW, aW, hCol, hm3a⟩
      have hrWL : rW.length = P.n := hCol.1
      have haWL : aW.length = P.n := hCol.2.1
      have hkMul : k.toNat = 8 * (k.toNat / 8) := by omega
      have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (P.n / 8) := by omega
      have hn8Bound : 8 * (P.n / 8) ≤ P.n := by omega
      sym =>
        fsteps_nogrp
        · tactic =>
            have hkLt : k.toNat < n8 := by omega
            have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
              bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
            rw [hk8]; omega
        · tactic =>
            rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ _ a0 ha0 _ pa0 hpa0 _ _
              p1 hp1 r1 hr1 _ pr1 hpr1 _ a1 ha1 _ pa1 hpa1 _ hmFin
            have hkLt : k.toNat < n8 := by omega
            have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
              bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
            have hS0 := primalResColInnerInv_stepVec (d := 2) hjLt3 (by omega) hxjWsL hCol
              hxjGet hgbj (lane_splatV4 bj) hp0 hr0 ha0
            rw [← hpr0, ← hpa0] at hS0
            rw [← hpr0] at hr1; rw [← hpa0] at ha1
            have hS1 := primalResColInnerInv_stepVec (d := 2) hjLt3 (by omega) hxjWsL hS0
              hxjGet hgbj (lane_splatV4 bj) hp1 hr1 ha1
            rw [← hpr1, ← hpa1] at hS1
            exact ⟨by omega, by omega, pr1, pa1,
              (show (k + 8#64).toNat = k.toNat + 4 + 4 by omega) ▸ hS1,
              sep_cast hmFin (by ac_rfl)⟩
        · ftactic =>
            refine wp_loop_inv_mu (ts := [i64])
              (fun (k, ()) m3b =>
                k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
                ∃ rW aW : List (BitVec 64),
                  PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
                  (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
              (fun (k, ()) => n4 - k.toNat)
              (fun J3b hJ3b => by
                sym => fsteps; tactic => exact ⟨by omega, by omega, rW, aW, hCol, hm3a⟩)
              (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
            clear hm3a
            rcases hinv3b with ⟨hkLe2, hkMod4, rW2, aW2, hCol2, hm3b⟩
            have hrW2L : rW2.length = P.n := hCol2.1
            have haW2L : aW2.length = P.n := hCol2.2.1
            have hkMul2 : k.toNat = 4 * (k.toNat / 4) := by omega
            have hn4Mul : (n.toNat &&& 18446744073709551612) = 4 * (P.n / 4) := by omega
            have hn4Bound : 4 * (P.n / 4) ≤ P.n := by omega
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hkLt : k.toNat < n4 := by omega
                  have hk4 : (k + (4 : BitVec 64)).toNat = k.toNat + 4 :=
                    bv64_add_toNat k 4 (by change k.toNat + 4 < 2 ^ 64; omega)
                  rw [hk4]; omega
              · tactic =>
                  rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ a0 ha0 _ pa0 hpa0 _ hmFin
                  have hkLt : k.toNat < n4 := by omega
                  have hk4 : (k + (4 : BitVec 64)).toNat = k.toNat + 4 :=
                    bv64_add_toNat k 4 (by change k.toNat + 4 < 2 ^ 64; omega)
                  have hS0 := primalResColInnerInv_stepVec (d := 2) hjLt3 (by omega) hxjWsL hCol2
                    hxjGet hgbj (lane_splatV4 bj) hp0 hr0 ha0
                  rw [← hpr0, ← hpa0] at hS0
                  exact ⟨by omega, by omega, pr0, pa0, hk4.symm ▸ hS0, sep_cast hmFin (by ac_rfl)⟩
              · tactic =>
                  exact hJtail k rW2 aW2 m3b (by omega) hCol2 hm3b

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
private theorem pu_col_tier3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hCol0 : PrimalResColInnerInv P β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier3Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  unfold puColTier3Sub
  have hn4Eq : (n.toNat &&& 18446744073709551612) = P.n - P.n % 4 := by
    rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n4 := P.n - P.n % 4
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_mu (ts := [i64])
        (fun (k, ()) m3a =>
          k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
          ∃ rW aW : List (BitVec 64),
            PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
        (fun (k, ()) => n4 - k.toNat)
        (fun J3a hJ3a => by
          sym => fsteps; tactic => exact ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
        (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
      clear hmIn0
      rcases hinv3a with ⟨hkLe, hkMod4, rW, aW, hCol, hm3a⟩
      have hrWL : rW.length = P.n := hCol.1
      have haWL : aW.length = P.n := hCol.2.1
      sym =>
        fsteps_nogrp
        · tactic =>
            have hkLt : k.toNat < n4 := by omega
            exact (bv64_measure_sub4 hkLt hkMod4 hPnLt64).2.2.1
        · tactic =>
            rename_i p0 hp0 p1 hp1 p2 hp2 p3 hp3
              r0 hr0 _ pr0 hpr0 _ _ r1 hr1 _ pr1 hpr1 _ _
              r2 hr2 _ pr2 hpr2 _ _ r3 hr3 _ pr3 hpr3 _ _
              a0 ha0 _ pa0 hpa0 _ _ a1 ha1 _ pa1 hpa1 _ _
              a2 ha2 _ pa2 hpa2 _ _ ha3 _ pa3 hpa3 _ hmFin
            have hkLt : k.toNat < n4 := by omega
            obtain ⟨hk4, hk3, _, hk4Le, hk4Mod⟩ := bv64_measure_sub4 hkLt hkMod4 hPnLt64
            have hStep4 := primalResColInnerInv_step4_pk hjLt3 hk3 hCol
              (hxjGet k.toNat (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hk3))
              (hxjGet (k.toNat + 1) (Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 3)
                k.toNat) hk3))
              (hxjGet (k.toNat + 2) (Nat.lt_trans (Nat.add_lt_add_left (by decide : 2 < 3)
                k.toNat) hk3))
              (hxjGet (k.toNat + 3) hk3) hgbj hp0 hp1 hp2 hp3
              hpr0 hpr1 hpr2 hpr3 hpa0 hpa1 hpa2 hpa3 hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3
            exact ⟨hk4Le, hk4Mod, pr3, pa3, hk4.symm ▸ hStep4, sep_cast hmFin (by ac_rfl)⟩
        · tactic =>
            exact hJtail k rW aW m3a (by omega) hCol hm3a

private theorem pu_res_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hInitAll : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64)) 0 0 rWs aWs)
    (hml : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
          P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
      Q (true, ()) m') :
    wp Γ Q X (puResSub probPtr betaPtr work2nPtr outPtr ps.n ps.p aPtr) ml := by
  unfold puResSub
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _,
    hxL, _, _, _, _, _, _, _, hX, _, _, _, _⟩
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPnLt64 : P.n < 2 ^ 64 := by omega
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
         array (t := i32) ps.pGroupKind pb.gKindWs ⋆
         array64 ps.pGroupW pb.gWws
  obtain ⟨R_l3, hRl3Def⟩ : ∃ R_l3 : Mem 64 → Prop,
      R_l3 = (array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        grpMem ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
          out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) :=
    ⟨_, rfl⟩
  have hmL3 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
        ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := by
    dsimp only [PuMem] at hml; rw [hRl3Def]; exact sep_cast hml (by dsimp only [grpMem]; ac_rfl)
  clear hml
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j3, nnz, ()) m3 =>
      ∃ rWs3 aWs3 : List (BitVec 64),
        PrimalResOuterInv P β j3.toNat nnz.toNat rWs3 aWs3 ∧
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
            ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
            ps.pGroupW] ⋆
          array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_l3) m3)
    (fun (j3, _, ()) => P.p - j3.toNat)
    (fun J3 hJ3 => ?_) (fun J3 (j3, nnz, ()) m3 hinv3 ih3 => ?_)
  · sym => fsteps; tactic => exact ⟨rWs, aWs, hInitAll, hmL3⟩
  clear hmL3
  rcases hinv3 with ⟨rWs3, aWs3, hOut3, hm3⟩
  have hjLe3 : j3.toNat ≤ P.p := hOut3.1
  have hnnzLe3 : nnz.toNat ≤ j3.toNat := hOut3.2.1
  have hrL3 : rWs3.length = P.n := hOut3.2.2.1
  have haL3 : aWs3.length = P.n := hOut3.2.2.2.1
  sym =>
    fsteps_nogrp
    · -- Loop 3 body: join point after `if (bj != 0.0)`
      fstep
      ftactic =>
        have hjLt3 : j3.toNat < P.p := by omega
        have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64)) (m' : Mem 64),
            PrimalResOuterInv P β (j3.toNat + 1) nnz'.toNat rWs' aWs' →
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
              array64 work2nPtr rWs' ⋆ array64 aPtr aWs' ⋆ R_l3) m' →
            J (nnz', ()) m' := by
          intro nnz' rWs' aWs' m' hOutNext hmNext
          apply hJ (nnz', ()) m'
          sym =>
            fsteps
            · tactic => have hj1 := bv64_add1_toNat j3 (by omega); rw [hj1]; omega
            · tactic =>
                have hj1 := bv64_add1_toNat j3 (by omega)
                exact ⟨rWs', aWs', hj1.symm ▸ hOutNext, hmNext⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · -- Branch `bj != 0.0`: Loop 3a (4-way unrolled) + Loop 3b (tail)
            ftactic =>
              have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 := bv64_add1_toNat nnz (by omega)
              let n4 : Nat := (ps.n &&& ~~~3#64).toNat
              have hn4Eq : n4 = P.n - P.n % 4 := by
                dsimp only [n4]; rw [bv64_and_not3_toNat, hPn]
              let xjOff : Nat := j3.toNat * P.n
              have hxjMul : (j3 * ps.n).toNat = xjOff := by
                rw [BitVec.toNat_mul, hPn]
                have h1 := Nat.mul_le_mul (show j3.toNat ≤ 1048576 by omega)
                  (show P.n ≤ 1048576 by omega)
                exact Nat.mod_eq_of_lt (by omega)
              have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) =
                  ps.pX + (j3 * ps.n) * 8#64 :=
                (addr_mul8 ps.pX (j3 * ps.n) xjOff hxjMul).symm
              have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
                dsimp only [xjOff]
                have h1 : (j3.toNat + 1) * P.n ≤ P.p * P.n :=
                  Nat.mul_le_mul_right P.n (by omega)
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; omega
              obtain ⟨xjWs, hxjWsDef⟩ : ∃ xjWs : List (BitVec 64),
                  xjWs = (pb.xWs.drop xjOff).take P.n := ⟨_, rfl⟩
              have hxjWsL : xjWs.length = P.n := by rw [hxjWsDef]; simp; omega
              obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop,
                  Rxj = (array64 ps.pX (pb.xWs.take xjOff) ⋆
                    array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n)))
                      (pb.xWs.drop (xjOff + P.n))) := ⟨_, rfl⟩
              have hSliceEq : array64 ps.pX pb.xWs =
                  (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆ Rxj) := by
                rw [hxjWsDef, hRxjDef,
                  array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
              obtain ⟨R_in, hRinDef⟩ : ∃ R_in : Mem 64 → Prop,
                  R_in = (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                      ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                    Rxj ⋆ array64 betaPtr betaWs ⋆ R_l3) := ⟨_, rfl⟩
              have hmIn0 : (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆
                  array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 := by
                rw [hSliceEq] at hm3; rw [hRinDef]; exact sep_cast hm3 (by ac_rfl)
              clear hm3
              generalize hxjPtrDef :
                ps.pX + (j3 * ps.n) * 8#64 = xjPtr at hSliceEq hmIn0 ⊢
              have hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
                  f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩ := by
                intro idx hi
                have hget : xjWs[idx]'(by omega) = pb.xWs.getD (xjOff + idx) 0#64 := by
                  simp only [hxjWsDef, List.getElem_take, List.getElem_drop]
                  exact getElem_eq_getD pb.xWs 0#64 (by omega) rfl
                rw [hget]; exact (hX ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩).2
              have hgbj : f64ValRat (betaWs[j3.toNat]'(by omega)) = β ⟨j3.toNat, hjLt3⟩ := by
                rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]
              -- 3-tier column update (`v8f64` >= 256, `v4f64` >= 128, 4x scalar) + shared tail
              sym =>
                fstep
                ftactic =>
                have hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
                    k.toNat ≤ P.n → PrimalResColInnerInv P β j3.toNat nnz.toNat k.toNat rW aW →
                    (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
                    J (k, ()) m' := by
                  intro k0 rW0 aW0 m0 hk0Le hCol0 hm0
                  apply hJ (k0, ()) m0
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv_mu (ts := [i64])
                        (fun (kt, ()) m3b =>
                          kt.toNat ≤ P.n ∧
                          ∃ rWt aWt : List (BitVec 64),
                            PrimalResColInnerInv P β j3.toNat nnz.toNat kt.toNat rWt aWt ∧
                            (array64 xjPtr xjWs ⋆
                              array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m3b)
                        (fun (kt, ()) => P.n - kt.toNat)
                        (fun J3b hJ3b => by
                          sym => fsteps; tactic => exact ⟨hk0Le, rW0, aW0, hCol0, hm0⟩)
                        (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
                      clear hm0
                      rcases hinv3b with ⟨hktLe, rWt, aWt, hColT, hm3b⟩
                      have hrWtL : rWt.length = P.n := hColT.1
                      have haWtL : aWt.length = P.n := hColT.2.1
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hktLt : kt.toNat < P.n := hPn ▸ (by assumption)
                            exact (bv64_measure_sub1 hktLt hPnLt64).2.2
                        · tactic =>
                            rename_i pk hpk rk hrk _ pr hpr _ _ hak _ pa hpa _ hmFin
                            have hktLt : kt.toNat < P.n := hPn ▸ (by assumption)
                            obtain ⟨hkt1, hkt1Le, _⟩ := bv64_measure_sub1 hktLt hPnLt64
                            have hgr := getElem_eq_getD rWt 0#64
                              (i := kt.toNat) (j := kt.toNat) (hrWtL.symm ▸ hktLt) rfl
                            have hga := getElem_eq_getD aWt 0#64
                              (i := kt.toNat) (j := kt.toNat) (haWtL.symm ▸ hktLt) rfl
                            rw [hgr] at hrk; rw [hga] at hak
                            have hStep1 := primalResColInnerInv_step1 hjLt3 hktLt hColT
                              (hxjGet kt.toNat hktLt) hgbj hpk hrk hak
                            subst hpr hpa
                            exact ⟨hkt1Le, _, _, hkt1.symm ▸ hStep1, sep_cast hmFin (by ac_rfl)⟩
                        -- Exit Loop 3b (`kt = P.n`): rejoin outer Loop 3!
                        tactic =>
                          have hktNot : ¬kt.toNat < P.n := hPn ▸ (by assumption)
                          have hktEq : kt.toNat = P.n := nat_eq_of_le_not_lt hktLe hktNot
                          have hDone := primalResOuterInv_of_col_done hjLt3 hnnzLe3 (hktEq ▸ hColT)
                          have hmBack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX,
                                ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                              array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                              array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_l3) m3b := by
                            rw [hSliceEq]; rw [hRinDef] at hm3b
                            exact sep_cast hm3b (by ac_rfl)
                          exact hJcolOk (nnz + 1#64) rWt aWt m3b (hnnz1.symm ▸ hDone) hmBack
                clear hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h256 : (256 : BitVec 64).toNat = 256 := rfl
                      have hn256 : 256 ≤ P.n := by omega
                      fsplit_wp (pu_col_tier1_wp hPn hPnLt64 hn256 hjLt3 hxjWsL hxjGet hgbj
                        (primalResColInnerInv_of_outer hOut3) hmIn0 hJtail)
                  · fstep
                    ftactic =>
                      have hJtail2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
                          k.toNat ≤ P.n →
                          PrimalResColInnerInv P β j3.toNat nnz.toNat k.toNat rW aW →
                          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
                          J (k, ()) m' := fun k0 rW0 aW0 m0 hk0 hCol0 hm0 =>
                        hJ (k0, ()) m0 <| by
                          sym => fsteps_nogrp; tactic => exact hJtail k0 rW0 aW0 m0 hk0 hCol0 hm0
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h128 : (128 : BitVec 64).toNat = 128 := rfl
                            have hn128 : 128 ≤ P.n := by omega
                            fsplit_wp (pu_col_tier2_wp hPn hPnLt64 hn128 hjLt3 hxjWsL hxjGet hgbj
                              (primalResColInnerInv_of_outer hOut3) hmIn0 hJtail2)
                        · ftactic =>
                            fsplit_wp (pu_col_tier3_wp hPn hPnLt64 hjLt3 hxjWsL hxjGet hgbj
                              (primalResColInnerInv_of_outer hOut3) hmIn0 hJtail2)
          · -- Branch `bj == 0.0`: zero column, `β j = 0`, `nnz` unchanged
            tactic =>
              have hbjF := hBetaFin ⟨j3.toNat, hjLt3⟩
              have hgb : betaWs[j3.toNat]'(by omega) = betaWs.getD j3.toNat 0#64 :=
                getElem_eq_getD betaWs 0#64 (by omega) rfl
              have hbj0 : β ⟨j3.toNat, hjLt3⟩ = 0 := by
                by_cases h0 : β ⟨j3.toNat, hjLt3⟩ = 0
                · exact h0
                · exfalso
                  have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
                  have hcf : fcmpLeaf .ne .d (betaWs[j3.toNat]'(by omega))
                      0#64 = false := by assumption
                  rw [hgb] at hcf
                  exact Bool.false_ne_true (hcf.symm.trans h1)
              exact hJcolOk nnz rWs3 aWs3 m3 (primalResOuterInv_step_zero hjLt3 hOut3 hbj0) hm3
    -- Exit Loop 3 (`j3 = P.p`): Rump coefficients + Loop 4 + Loop 5
    ftactic =>
      have hj3Eq : j3.toNat = P.p := by omega
      have hOutFull : PrimalResOuterInv P β P.p nnz.toNat rWs3 aWs3 := hj3Eq ▸ hOut3
      have hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3 := by
        rw [hRl3Def] at hm3; dsimp only [PuMem]; exact sep_cast hm3 (by dsimp only [grpMem]; ac_rfl)
      dsimp only
      fsplit_wp (pu_fit_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm hVal0 hbetaL hBetaFin
        hBoxFeas hOutFull hm4 hRetFalse hRetTrue)

/-- `bwen_primal_upper` satisfies `bwenPrimalUpperSpec` with zero `sorry`. -/
public theorem bwen_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec) :
    ∀ xs m Q X, bwenPrimalUpperSpec xs m Q X →
      Func.wp Γ bwen_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, w2nWs, out0, R, hm, hVal, hbetaL, hw2nL, hQ⟩
  unfold Func.wp bwen_primal_upper_body
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _,
    _, hyL, _, _, _, hloL, hhiL, _, _, hY, hC, _, _⟩
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  let rWs0 : List (BitVec 64) := w2nWs.take P.n
  let aWs0 : List (BitVec 64) := w2nWs.drop P.n
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le (by omega)
  have haWs0L : aWs0.length = P.n := by simp [aWs0, hw2nL]; omega
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
         array (t := i32) ps.pGroupKind pb.gKindWs ⋆
         array64 ps.pGroupW pb.gWws
  have hmUnf0 : PuMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb
      betaWs rWs0 aWs0 out0 R mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
    rw [array64_split_at work2nPtr w2nWs P.n (by omega),
      (addr_mul8 work2nPtr ps.n P.n hPn).symm] at hm
    dsimp only [PuMem]; exact sep_cast hm (by dsimp only [rWs0, aWs0]; ac_rfl)
  clear hm
  dsimp only [PuMem] at hmUnf0
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
      have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
        (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
      have hmUnf := hmUnf0; clear hmUnf0
      have hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
          (errC : BitVec 64) (m' : Mem 64),
          rWs.length = P.n → aWs.length = P.n →
          PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
            { outS with P_hi := ivPInfBits, errCode := errC } R m' →
          Q (false, ()) m' := by
        intro rWs aWs outS errC m' hrL haL hm'
        refine hQ false (rWs ++ aWs) { outS with P_hi := ivPInfBits, errCode := errC } m'
          (by simp [hrL, haL]; omega) ?_ (fun h => nomatch h)
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
        dsimp only [PuMem] at hm'
        rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
        exact sep_cast hm' (by ac_rfl)
      have hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
          (pHi : BitVec 64) (m' : Mem 64),
          rWs.length = P.n → aWs.length = P.n →
          PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
            { outS with P_hi := pHi } R m' →
          (f64IsFinite pHi = true ∧
            (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
            P.BoxFeas β ∧
            ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi) →
          Q (true, ()) m' := by
        intro rWs aWs outS pHi m' hrL haL hm' hres
        refine hQ true (rWs ++ aWs) { outS with P_hi := pHi } m'
          (by simp [hrL, haL]; omega) ?_ (fun _ => hres)
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
        dsimp only [PuMem] at hm'
        rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
        exact sep_cast hm' (by ac_rfl)
      -- Loop 1: verify finiteness + box feasibility of `beta[0..p)`
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => j.toNat ≤ P.p ∧
          ∀ c : Fin P.p, c.val < j.toNat →
            f64IsFinite (betaWs.getD c.val 0#64) = true ∧
            loSat (P.lo c) (β c) ∧ hiSat (P.hi c) (β c))
        (fun (j, ()) => P.p - j.toNat)
        (fun Jb hJb => ?_) (fun Jb (j, ()) hinvB ihB => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
      rcases hinvB with ⟨hjLe, hfeas⟩
      sym =>
        fsteps_nogrp
        · -- Loop 1 body: `if (!iv_is_finite(bj) || !(lo <= bj && bj <= hi))`
          fstep
          ftactic =>
            have hjLt : j.toNat < P.p := by omega
            have hRetJ : J () mem := by
              apply hJ () mem
              sym =>
                fsteps
                tactic =>
                  dsimp only [ivPInfBits, bwenErrPrimalInfeas] at hRetFalse ⊢
                  exact hRetFalse rWs0 aWs0 out0 2#64 _ hrWs0L haWs0L
                    (by dsimp only [PuMem]; framecalc)
            clear hJ
            sym =>
              fsteps
              · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
              · tactic =>
                  have hj1 := bv64_add1_toNat j (by omega)
                  refine ⟨by rw [hj1]; omega, fun c hc => ?_⟩
                  rw [hj1] at hc
                  by_cases hcj : c.val = j.toNat
                  · have hcEq : c = ⟨j.toNat, hjLt⟩ := Fin.ext hcj; subst hcEq
                    have hgb : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                      getElem_eq_getD betaWs 0#64 (by omega) rfl
                    have hglo : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                      getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                    have hghi : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                      getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                    have hbf : f64IsFinite (betaWs.getD j.toNat 0#64) = true := by
                      rw [← hgb]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have hlo : loSat (P.lo ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) := by
                      have hle : fcmpLeaf .le .d (pb.loWs.getD j.toNat 0#64)
                          (betaWs.getD j.toNat 0#64) = true := by rw [← hglo, ← hgb]; assumption
                      exact loSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.1 hbf hle
                    have hhi : hiSat (P.hi ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) := by
                      have hle : fcmpLeaf .le .d (betaWs.getD j.toNat 0#64)
                          (pb.hiWs.getD j.toNat 0#64) = true := by rw [← hghi, ← hgb]; assumption
                      exact hiSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.2 hbf hle
                    exact ⟨hbf, hlo, hhi⟩
                  · exact hfeas c (by omega)
        -- Exit Loop 1 (`j = P.p`): Loop 2 initializes `r_hat[i] = y[i]`, `abs_hat[i] = |y[i]|`
        ftactic =>
          have hBoxFeas : P.BoxFeas β := fun c => (hfeas c (by omega)).2
          have hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true :=
            fun c => (hfeas c (by omega)).1
          obtain ⟨R_l2, hRl2Def⟩ : ∃ R_l2 : Mem 64 → Prop,
              R_l2 = (array64 ps.pX pb.xWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                grpMem ⋆ array64 betaPtr betaWs ⋆
                array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
                  out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
                R) := ⟨_, rfl⟩
          have hmL2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs0 ⋆ array64 aPtr aWs0 ⋆ R_l2) mem := by
            rw [hRl2Def]; exact sep_cast hmUnf (by dsimp only [grpMem]; ac_rfl)
          clear hmUnf
          refine wp_loop_inv_mu (ts := [i64])
            (fun (i, ()) ml => i.toNat ≤ P.n ∧
              ∃ rWs aWs : List (BitVec 64),
                rWs.length = P.n ∧ aWs.length = P.n ∧
                (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                    ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                    ps.pGroupW] ⋆
                  array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l2) ml ∧
                ∀ k : Fin P.n, k.val < i.toNat →
                  rWs.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
                  aWs.getD k.val 0#64 = (pb.yWs.getD k.val 0#64) &&& ivAbsMask)
            (fun (i, ()) => P.n - i.toNat)
            (fun J2 hJ2 => ?_) (fun J2 (i, ()) ml hinv2 ih2 => ?_)
          · sym =>
              fsteps
              tactic =>
                exact ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L, hmL2, fun _ h => by simp at h⟩
          clear hmL2
          rcases hinv2 with ⟨hiLe, rWs, aWs, hrL, haL, hml, hinit⟩
          sym =>
            fsteps_nogrp
            · tactic => have hiLt : i.toNat < P.n := by omega
                        have hi1 := bv64_add1_toNat i (by omega); rw [hi1]; omega
            · tactic =>
                have hiLt : i.toNat < P.n := by omega
                have hi1 := bv64_add1_toNat i (by omega)
                refine ⟨by rw [hi1]; omega,
                  rWs.set i.toNat (pb.yWs[i.toNat]'(by omega)),
                  aWs.set i.toNat ((pb.yWs[i.toNat]'(by omega)) &&& ivAbsMask),
                  by simp [hrL], by simp [haL],
                  by dsimp only [ivAbsMask]; framecalc, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k.val = i.toNat
                · rw [hki, getD_set_self rWs i.toNat _ 0#64 (by omega),
                    getD_set_self aWs i.toNat _ 0#64 (by omega),
                    getElem_eq_getD pb.yWs 0#64 (by omega) rfl]
                  exact ⟨rfl, rfl⟩
                · rw [getD_set_ne rWs i.toNat k.val _ 0#64 hki,
                    getD_set_ne aWs i.toNat k.val _ 0#64 hki]
                  exact hinit k (by omega)
            -- Exit Loop 2 (`i = P.n`): enter Loop 3 (`j < p`)
            ftactic =>
              have hInitAll : PrimalResOuterInv P β 0 0 rWs aWs :=
                primalResOuterInv_of_init hrL haL (fun k => (hY k).2)
                  (fun k => hinit k (by omega))
              have hmlP : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
                  out0 R ml := by
                rw [hRl2Def] at hml; dsimp only [PuMem]
                exact sep_cast hml (by dsimp only [grpMem]; ac_rfl)
              dsimp only
              fsplit_wp (pu_res_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm hVal0 hbetaL
                hBetaFin hBoxFeas hInitAll hmlP hRetFalse hRetTrue)

#assert_std3 primalResRowState_init
#assert_std3 primalResRowState_step
#assert_std3 primalResRowState_zero_eq
#assert_std3 primalResRowState_rump_upper
#assert_std3 primalResRowState_rump_lower
#assert_std3 primalResColInnerInv_step1
#assert_std3 primalResColInnerInv_step4
#assert_std3 bwen_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
