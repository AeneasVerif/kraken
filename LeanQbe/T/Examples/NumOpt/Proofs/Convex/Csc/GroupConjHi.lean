/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Csc.GroupConjHi`: WP Proof for `bwen_csc_group_conj_hi` (`<= std3`)

Verifies `bwen_csc_group_conj_hi` (`bwen_csc_checker.h:549-773`) against `bwenCscGroupConjHiSpec`
across all 5 Tier-1/Tier-2 cases, delegating every sparse column dot to `bwen_csc_dot_col`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Csc.GroupConjHi

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Helpers & Spatial Footprint Wrappers -/

private def IvMaxSpec (a b r : BitVec 64) : Prop :=
  f64IsFinite r = true ∧ f64ValRat a ≤ f64ValRat r ∧ f64ValRat b ≤ f64ValRat r

private theorem elitist_pure_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v : RVec P.p) {mHi twoGwLo res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g) (hmNN : 0 ≤ mHi)
    (hmBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v j - P.lamPos j ≤ mHi ∧ -v j - P.lamNeg j ≤ mHi)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hres : ratSq mHi / twoGwLo ≤ res) : P.BlockConjBound g v res := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (v j)
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  have hbase := P.blockConj_elitist g v u (fun _ => 0) hkind hgw hmNN
    (fun j h1 h2 => by
      have ⟨hp, hn⟩ := hmBd j h1 h2
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      dsimp only [u]; unfold ratSoftAsym
      by_cases hgt : P.lamPos j < v j
      · simp only [hgt, ↓reduceIte, rat_abs_eq]; split <;> grind
      · by_cases hlt : v j < -P.lamNeg j
        · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]; split <;> grind
        · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]; split <;> grind)
    (fun j _ _ z _ _ => by
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq z :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg z)
      have hvu : -P.lamNeg j ≤ v j - u j ∧ v j - u j ≤ P.lamPos j := by
        dsimp only [u]; unfold ratSoftAsym
        by_cases hgt : P.lamPos j < v j
        · simp [hgt]; grind
        · by_cases hlt : v j < -P.lamNeg j
          · simp [hgt, hlt]; grind
          · simp [hgt, hlt]; grind
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      by_cases hz : 0 ≤ z
      · by_cases hz0 : z ≤ 0
        · have : z = 0 := by grind
          subst this; simp [ratSq]; grind
        · simp only [hz, hz0, ↓reduceIte]
          have := Rat.mul_le_mul_of_nonneg_right hvu.2 hz; grind
      · have hz' : z ≤ 0 := by grind
        simp only [hz, hz', ↓reduceIte]
        have := Rat.mul_le_mul_of_nonneg_right (by grind : -(v j - u j) ≤ P.lamNeg j)
          (by grind : 0 ≤ -z); grind)
  rw [h0sum] at hbase
  have hdivLe : ratSq mHi / (2 * P.gWeight g) ≤ ratSq mHi / twoGwLo := by
    have h1 := rat_one_div_le_one_div htwo htwoLe
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (ratSq_nonneg mHi); grind
  exact blockConjBound_mono hbase (by grind)

private theorem elitist_general_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {uMax twoGwLo h1 h2 res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g) (huMaxNN : 0 ≤ uMax)
    (huBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax)
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        (v j - u j) * z ≤ P.penCoord j z + c j)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hh1 : ratSq uMax / twoGwLo ≤ h1) (hh2 : rangeSum (P.g0 g) (P.g1 g) c ≤ h2)
    (hres : h1 + h2 ≤ res) : P.BlockConjBound g v res := by
  have hbase := P.blockConj_elitist g v u c hkind hgw huMaxNN huBd hcBd
  have hdivLe : ratSq uMax / (2 * P.gWeight g) ≤ ratSq uMax / twoGwLo := by
    have h1' := rat_one_div_le_one_div htwo htwoLe
    have h2' := Rat.mul_le_mul_of_nonneg_left h1' (ratSq_nonneg uMax); grind
  exact blockConjBound_mono hbase (by grind)

private theorem elitist_gen_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {uMax uMax' uj h2Hi cj h2Hi' : BitVec 64}
    (huLe : f64ValRat uMax ≤ f64ValRat uMax') (hujBd : (f64ValRat uj).abs ≤ f64ValRat uMax')
    (hPrev : f64IsFinite h2Hi = true →
      ∃ u c : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j → (u k).abs ≤ f64ValRat uMax) ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat h2Hi)
    (hCj : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAdd : f64IsFinite h2Hi' = true → f64IsFinite h2Hi = true ∧ f64IsFinite cj = true ∧
      f64ValRat h2Hi + f64ValRat cj ≤ f64ValRat h2Hi') :
    f64IsFinite h2Hi' = true →
      ∃ u' c' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 → (u' k).abs ≤ f64ValRat uMax') ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat h2Hi' := by
  intro hf'
  obtain ⟨hfH, _, hle⟩ := hAdd hf'
  obtain ⟨u, c, hu, hc, hsum⟩ := hPrev hfH
  refine ⟨fun k => if k.val = j then f64ValRat uj else u k,
    fun k => if k.val = j then f64ValRat cj else c k, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact hujBd
    · simp only [hkj, ↓reduceIte]; exact Rat.le_trans (hu k hk1 (by omega)) huLe
  · intro k hk1 hk2 z hlo hhi
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]; exact hc k hk1 (by omega) z hlo hhi
  · rw [rangeSum_update hg0 hj c (f64ValRat cj)]; grind

private theorem groupSgl_pure_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v s : RVec P.p) {sqHi normHi : Rat} (hkind : P.gKind g = .groupSgl)
    (hsBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      0 ≤ s j ∧ v j - P.lamPos j ≤ s j ∧ -v j - P.lamNeg j ≤ s j)
    (hsq : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (s j)) ≤ sqHi)
    (hnormNN : 0 ≤ normHi) (hsqLe : sqHi ≤ ratSq normHi) (hnormLe : normHi ≤ P.gWeight g) :
    P.BlockConjBound g v (f64ValRat 0#64) := by
  rw [f64ValRat_zero]
  have hsqGw := ratSq_le_of_le_nonneg hnormNN hnormLe
  exact P.blockConj_groupSgl_pure g v s hkind hsBd (by grind)

private theorem sq_sum_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {sqHi sj sqj sqHi' : BitVec 64}
    (hPrev : f64IsFinite sqHi = true →
      ∃ s : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          0 ≤ s k ∧ v k - P.lamPos k ≤ s k ∧ -v k - P.lamNeg k ≤ s k) ∧
        rangeSum g0 j (fun k => ratSq (s k)) ≤ f64ValRat sqHi)
    (hsj : 0 ≤ f64ValRat sj ∧ v ⟨j, hj⟩ - P.lamPos ⟨j, hj⟩ ≤ f64ValRat sj ∧
      -v ⟨j, hj⟩ - P.lamNeg ⟨j, hj⟩ ≤ f64ValRat sj)
    (hMul : f64IsFinite sqj = true → f64IsFinite sj = true ∧ f64IsFinite sj = true ∧
      f64ValRat sj * f64ValRat sj ≤ f64ValRat sqj)
    (hAdd : f64IsFinite sqHi' = true → f64IsFinite sqHi = true ∧ f64IsFinite sqj = true ∧
      f64ValRat sqHi + f64ValRat sqj ≤ f64ValRat sqHi') :
    f64IsFinite sqHi' = true →
      ∃ s' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          0 ≤ s' k ∧ v k - P.lamPos k ≤ s' k ∧ -v k - P.lamNeg k ≤ s' k) ∧
        rangeSum g0 (j + 1) (fun k => ratSq (s' k)) ≤ f64ValRat sqHi' := by
  intro hf'
  obtain ⟨hfS, hfq, haddLe⟩ := hAdd hf'
  obtain ⟨_, _, hmulLe⟩ := hMul hfq
  obtain ⟨s, hs, hsum⟩ := hPrev hfS
  let s' : RVec P.p := fun k => if k.val = j then f64ValRat sj else s k
  refine ⟨s', ?_, ?_⟩
  · intro k hk1 hk2; dsimp only [s']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; rw [show k = ⟨j, hj⟩ from Fin.ext hkj]; exact hsj
    · simp only [hkj, ↓reduceIte]; exact hs k hk1 (by omega)
  · have hEq : (fun k : Fin P.p => ratSq (s' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat sj) else ratSq (s k) := by
      funext k; dsimp only [s']; split <;> rfl
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (s k)) (ratSq (f64ValRat sj))]
    change ratSq (f64ValRat sj) ≤ f64ValRat sqj at hmulLe; grind

private theorem fused_sgl_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {usq uj usqj usq' h2 cj h2' : BitVec 64}
    (hPrev : f64IsFinite usq = true → f64IsFinite h2 = true →
      ∃ u c : RVec P.p,
        rangeSum g0 j (fun k => ratSq (u k)) ≤ f64ValRat usq ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat h2)
    (hMul : f64IsFinite usqj = true → f64IsFinite uj = true ∧ f64IsFinite uj = true ∧
      f64ValRat uj * f64ValRat uj ≤ f64ValRat usqj)
    (hAddU : f64IsFinite usq' = true → f64IsFinite usq = true ∧ f64IsFinite usqj = true ∧
      f64ValRat usq + f64ValRat usqj ≤ f64ValRat usq')
    (hCj : f64IsFinite cj = true →
      ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
        (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAddH : f64IsFinite h2' = true → f64IsFinite h2 = true ∧ f64IsFinite cj = true ∧
      f64ValRat h2 + f64ValRat cj ≤ f64ValRat h2') :
    f64IsFinite usq' = true → f64IsFinite h2' = true →
      ∃ u' c' : RVec P.p,
        rangeSum g0 (j + 1) (fun k => ratSq (u' k)) ≤ f64ValRat usq' ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat h2' := by
  intro hfu' hfh'
  obtain ⟨hfu, hfq, haddU⟩ := hAddU hfu'
  obtain ⟨_, _, hmulU⟩ := hMul hfq
  obtain ⟨hfh, hfcj, haddH⟩ := hAddH hfh'
  obtain ⟨u, c, husq, hc, hsum⟩ := hPrev hfu hfh
  let u' : RVec P.p := fun k => if k.val = j then f64ValRat uj else u k
  let c' : RVec P.p := fun k => if k.val = j then f64ValRat cj else c k
  refine ⟨u', c', ?_, ?_, ?_⟩
  · have hEq : (fun k : Fin P.p => ratSq (u' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat uj) else ratSq (u k) := by
      funext k; dsimp only [u']; split <;> rfl
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (u k)) (ratSq (f64ValRat uj))]
    change ratSq (f64ValRat uj) ≤ f64ValRat usqj at hmulU; grind
  · intro k hk1 hk2 z hlo hhi; dsimp only [u', c']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj hfcj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]; exact hc k hk1 (by omega) z hlo hhi
  · dsimp only [c']; rw [rangeSum_update hg0 hj c (f64ValRat cj)]; grind

private theorem f64ValRat_fmul_zero_left {b : BitVec 64} (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Mul 0#64 b) = true) : f64ValRat (f64Mul 0#64 b) = 0 := by
  have hnear := fmul_isNearestF64 f64IsFinite_zero hb hfin
  have h := hnear.2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero] at h
  have h0mul : (0 : Rat) * f64ValRat b = 0 := by grind
  have h00 : ((0 : Rat) - 0).abs = 0 := by
    rw [show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]; decide
  have hsub : f64ValRat (f64Mul 0#64 b) - 0 = f64ValRat (f64Mul 0#64 b) := by grind
  rw [h0mul, h00, hsub, rat_abs_le_iff] at h; grind

private def CscGrpRest (ps : BwenCscProbStruct) (pb : CscProbBufs)
    (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
    array64 ps.pVals pb.valsWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 thetaPtr thetaWs ⋆ R)

private def CscGrpFlat (probPtr betaPtr thetaPtr outPtr : BitVec 64) (ps : BwenCscProbStruct)
    (pb : CscProbBufs) (betaWs thetaWs : List (BitVec 64)) (outL : BwenCertOutStruct)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx, ps.pVals, ps.pY,
    ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
  array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
    outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
  CscGrpRest ps pb thetaPtr thetaWs R

private theorem cscGrpFlat_of_mem {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CscProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m) :
    CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m := by
  unfold CscGrpFlat CscGrpRest Shield
  unfold CscProbMem BwenCscProbMem BwenCscProbStruct.toWords BwenCertOutMem
    BwenCertOutStruct.toWords at hm
  exact sep_cast hm (by fperm)

private theorem mem_of_cscGrpFlat {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    (CscProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m := by
  unfold CscGrpFlat CscGrpRest Shield at hm
  unfold CscProbMem BwenCscProbMem BwenCscProbStruct.toWords BwenCertOutMem
    BwenCertOutStruct.toWords
  exact sep_cast hm (by fperm)

private abbrev CscGrpQFlat (Q : Post [f64]) (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
    OutPres out0 outL →
    CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
    (f64IsFinite r = true →
      P.BlockConjBound gF (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
        (f64ValRat r)) →
    Q (r, ()) ml

private abbrev CscGrpPInf (Q : Post [f64]) (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Prop :=
  ∀ (outL : BwenCertOutStruct) (ml : Mem 64),
    OutPres out0 outL →
    CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
    Q (ivPInfBits, ()) ml

private theorem csc_dot_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr j uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, f64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hPres : OutPres out0 outL)
    (hf : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hargs : vals args = (probPtr, j, thetaPtr, uOverDenHi, outPtr, ()))
    (hVal : ValidatedCscProb ps pb M P) (hthetaL : thetaWs.length = P.n)
    (hjp : j.toNat < P.p) (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      (ok = true → f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
        f64ValRat out'.tmp_lo ≤
          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjp⟩ ∧
        P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjp⟩ ≤
          f64ValRat out'.tmp_hi) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "bwen_csc_dot_col" args k) m := by
  refine head_wp_call hargs (hDot (probPtr, j, thetaPtr, uOverDenHi, outPtr, ()) m _ X
    ⟨ps, pb, M, P, thetaWs, outL, (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ R,
      sep_cast (mem_of_cscGrpFlat hf) (by fperm), hVal, hthetaL, hjp,
      fun ok out' m' hEq hok => ?_⟩)
  rcases hEq with ⟨h1, h2, h3, h4, h5, h6, h7, hm'⟩
  have hPres' : OutPres out0 out' :=
    ⟨h1.trans hPres.1, h2.trans hPres.2.1, h3.trans hPres.2.2.1, h4.trans hPres.2.2.2.1,
     h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1, h7.trans hPres.2.2.2.2.2.2⟩
  refine hk ok out' m' hPres' (cscGrpFlat_of_mem (sep_cast hm' (by fperm))) fun hT => ?_
  obtain ⟨hfLo, hfHi, hBd⟩ := hok hT
  exact ⟨hfLo, hfHi, hBd hCtx⟩

private theorem csc_coord_conj_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr j vLo vHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, f64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hf : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hargs : vals args = (probPtr, j, vLo, vHi, ()))
    (hVal : ValidatedCscProb ps pb M P) (hjp : j.toNat < P.p)
    (hk : ∀ r : BitVec 64,
      (f64IsFinite r = true → f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
        ∀ v z : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
          loSat (P.lo ⟨j.toNat, hjp⟩) z → hiSat (P.hi ⟨j.toNat, hjp⟩) z →
          v * z ≤ P.penCoord ⟨j.toNat, hjp⟩ z + f64ValRat r) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call "bwen_csc_coord_conj_hi" args k) m :=
  head_wp_call hargs (hCoord (probPtr, j, vLo, vHi, ()) m _ X
    ⟨ps, pb, M, P,
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R,
      sep_cast (mem_of_cscGrpFlat hf) (by fperm), hVal, hjp, hk⟩)

private def CscCase5JoinInv (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop)
    (useBetaDir : Bool) (scale : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (outJ : BwenCertOutStruct) (u : RVec P.p),
    OutPres out0 outJ ∧
    CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outJ R mJ ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (u k)) ≤ ratSq (P.gWeight gF) ∧
    (useBetaDir = false → ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → u k = 0) ∧
    (useBetaDir = true → ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      ∀ uj : BitVec 64,
        floatResultRel .d (UnpackedFloat.mul .binary64
          (unpackFloat .d scale) (unpackFloat .d (betaWs.getD k.val 0#64))) uj →
        f64IsFinite uj = true → f64ValRat uj = u k)

private theorem csc_case5_join_zero {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} (useBetaDir : Bool) (hPres : OutPres out0 outL)
    (hf : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R
      useBetaDir 0#64 m := by
  refine ⟨outL, fun _ => 0, hPres, hf, ?_, fun _ _ _ _ => rfl, fun _ k _ _ uj hRel hujF => ?_⟩
  · have h0 : rangeSum (p := P.p) (P.g0 gF) (P.g1 gF) (fun _ => ratSq 0) = 0 := by
      unfold rangeSum ratSq
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> grind), finSum_zero]
    rw [h0]; exact ratSq_nonneg _
  · have hujEq : uj = f64Mul 0#64 (betaWs.getD k.val 0#64) :=
      (floatResultRel_eq_pack_of_finite hRel hujF).2
    have hbF : f64IsFinite (betaWs.getD k.val 0#64) = true :=
      (f64IsFinite_operands_of_fmul (hujEq ▸ hujF)).2
    rw [hujEq]; exact f64ValRat_fmul_zero_left hbF (hujEq ▸ hujF)

private theorem csc_case5_join_beta_ok {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {scale usqChk unormChk : BitVec 64}
    (hPres : OutPres out0 outL)
    (hf : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hUsq : f64IsFinite usqChk = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun k : Fin P.p =>
        ratSq (f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)))) ≤ f64ValRat usqChk)
    (hSqrt : f64IsFinite unormChk = true → f64IsFinite usqChk = true ∧
      0 ≤ f64ValRat usqChk ∧ 0 ≤ f64ValRat unormChk ∧
      f64ValRat usqChk ≤ ratSq (f64ValRat unormChk))
    (hunF : f64IsFinite unormChk = true) (hunLe : f64ValRat unormChk ≤ P.gWeight gF) :
    CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R
      true scale m := by
  obtain ⟨husqF, _, hunNN, husqLe⟩ := hSqrt hunF
  have hsqGw := ratSq_le_of_le_nonneg hunNN hunLe
  refine ⟨outL, fun k => f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)), hPres, hf,
    Rat.le_trans (hUsq husqF) (Rat.le_trans husqLe hsqGw), (fun h => nomatch h),
    fun _ k _ _ uj hRel hujF => ?_⟩
  rw [(floatResultRel_eq_pack_of_finite hRel hujF).2]

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for the 5 Dispatch Cases -/

private c0_subexpr! cscGrpDispatchSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! cscCase1BwenSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, body 0]

private c0_subexpr! cscCase23ElitistSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
   to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzT]

private c0_subexpr! cscCase2PureElitistSub from cscCase23ElitistSub at
  [to_group, body 0]

private c0_subexpr! cscCase3GenElitistSub from cscCase23ElitistSub at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! cscCase4PureSglSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
   to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! cscCase5GenSglSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
   to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! cscCase5Loop12Sub from cscCase5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! cscCase5aSglSub from cscCase5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! cscCase5bSglSub from cscCase5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private c0_subexpr! cscCase5bFusedSub from cscCase5bSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

/-! ## 3. Case 1 (BWEN / `gw == 0`), Case 2 (Pure Elitist), Case 3 (General Elitist) -/

private theorem csc_case1_bwen_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hBwenOrZero : P.gKind gF = .bwen ∨ P.gWeight gF = 0)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase1BwenSub probPtr thetaPtr outPtr g0 g1 uOverDenHi) mem := by
  unfold cscCase1BwenSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  refine wp_loop_inv (ts := [f64, i64])
    (fun (sumHi, j, ()) ml => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite sumHi = true →
          ∃ c : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
              ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                P.xtVec θ k * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat j.toNat c ≤ f64ValRat sumHi))
    (fun (_, j, ()) _ => g1.toNat - j.toNat)
    (fun J1 hJ1 => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, out0, hPres0, hf0, fun _ =>
            ⟨fun _ => 0, fun _ h1 h2 => by omega, ?_⟩⟩
          rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl)
    (fun J1 (sumHi, j, ()) ml ⟨hjGe, hjLe, outL, hPresL, hfL, hSumInv⟩ ih1 => ?_)
  clear hf0
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : j.toNat < g1.toNat := by assumption
        have hjp : j.toNat < P.p := by omega
        refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
          fun ok out1 m1 hPres1 hf1 hok => ?_
        cases ok
        · sym => fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
        have hU1 := hf1; unfold CscGrpFlat at hU1
        sym =>
          fsteps_nogrp
          ftactic =>
            refine csc_coord_conj_grp_wp hCoord hf1 rfl hVal hjp fun cj hcj => ?_
            sym =>
              fsteps_nogrp
              · fcall hAddHi; rename_i sumHi' hAdd
                fsteps_nogrp
                · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
                · tactic =>
                    have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                    have hcjF := (f64IsFinite_iff_expMask cj).mpr (by assumption)
                    obtain ⟨_, _, hcjBd⟩ := hcj hcjF
                    refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, out1, hPres1, hf1, ?_⟩
                    rw [hj1]
                    exact coord_sum_step hjGe hjp hSumInv
                      (fun z hlo hhi => hcjBd (P.xtVec θ ⟨j.toNat, hjp⟩) z hloLe hhiGe hlo hhi)
                      hAdd
              · tactic => exact hPinf out1 m1 hPres1 hf1
    · tactic =>
        have hjEq : j.toNat = g1.toNat := by omega
        refine hQflat sumHi outL ml hPresL hfL fun hfS => ?_
        obtain ⟨c, hc, hsum⟩ := hSumInv hfS
        rw [hg0Eq, hjEq, hg1Eq] at hsum
        exact blockConjBound_mono
          (P.blockConj_bwen gF (P.xtVec θ) c hBwenOrZero
            (fun k hk1 hk2 => hc k (by omega) (by omega))) hsum

private theorem csc_case2_pure_elitist_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hVal : ValidatedCscProb ps pb M P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindEl : P.gKind gF = .elitist) (hgwV : f64ValRat gw = P.gWeight gF)
    (hgwPos : 0 < P.gWeight gF) (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase2PureElitistSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi) mem := by
  unfold cscCase2PureElitistSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hlpL := hVal.hlpL; have hlnL := hVal.hlnL; have hC := hVal.hC
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  refine wp_loop_inv (ts := [f64, i64])
    (fun (mHi, j, ()) ml => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      f64IsFinite mHi = true ∧ 0 ≤ f64ValRat mHi ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        ∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
          P.xtVec θ k - P.lamPos k ≤ f64ValRat mHi ∧ -P.xtVec θ k - P.lamNeg k ≤ f64ValRat mHi)
    (fun (_, j, ()) _ => g1.toNat - j.toNat)
    (fun J2 hJ2 => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, by rw [f64ValRat_zero']; exact Rat.le_refl,
            out0, hPres0, hf0, fun _ h1 h2 => by omega⟩)
    (fun J2 (mHi, j, ()) ml ⟨hjGe, hjLe, hmF, hmNN, outL, hPresL, hfL, hmBd⟩ ih2 => ?_)
  clear hf0
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : j.toNat < g1.toNat := by assumption
        have hjp : j.toNat < P.p := by omega
        refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
          fun ok out1 m1 hPres1 hf1 hok => ?_
        cases ok
        · sym => fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
        have hU1 := hf1; unfold CscGrpFlat at hU1
        sym =>
          fsteps_nogrp; fcall hSubHi; rename_i sp hsp
          fsteps_nogrp; fcall hSubHi; rename_i sn hsn
          fsteps_nogrp
          fjoin0_same
          · fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
          fsteps_nogrp
          ftactic =>
            have hspF := (f64IsFinite_iff_expMask sp).mpr (by assumption)
            have hsnF := (f64IsFinite_iff_expMask sn).mpr (by assumption)
            fjoin_same (fun (mx1 : BitVec 64) => IvMaxSpec sp sn mx1)
            rotate_left
            · set_option framecalc.normIdx false in
              sym =>
                fsteps
                · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite hspF)
                · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite hsnF)
                · tactic => exact ⟨hspF, Rat.le_refl, Rat.le_of_lt
                    ((fcmpLeaf_eq_rat_gt hspF hsnF).mp (by assumption))⟩
                · tactic => exact ⟨hsnF, f64_le_of_not_gt hspF hsnF (by assumption), Rat.le_refl⟩
            rename_i hmx1
            sym =>
              fsteps_nogrp
              ftactic =>
                fjoin_same (fun (sj : BitVec 64) => IvMaxSpec 0#64 mx1 sj)
                rotate_left
                · set_option framecalc.normIdx false in
                  sym =>
                    fsteps
                    · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite hmx1.1)
                    · tactic => exact ⟨f64IsFinite_zero, Rat.le_refl, Rat.le_of_lt
                        ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp (by assumption))⟩
                    · tactic => exact ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero
                        hmx1.1 (by assumption), Rat.le_refl⟩
                rename_i hsj
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    fjoin_same (fun (mHi' : BitVec 64) => IvMaxSpec mHi sj mHi')
                    rotate_left
                    · set_option framecalc.normIdx false in
                      sym =>
                        fsteps
                        · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite hmF)
                        · tactic =>
                            exact absurd (by assumption) (not_abs_gt_expMask_of_finite hsj.1)
                        · tactic => exact ⟨hmF, Rat.le_refl, Rat.le_of_lt
                            ((fcmpLeaf_eq_rat_gt hmF hsj.1).mp (by assumption))⟩
                        · tactic => exact ⟨hsj.1, f64_le_of_not_gt hmF hsj.1 (by assumption),
                            Rat.le_refl⟩
                    rename_i hmHi'
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
                      · tactic =>
                          have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                          have hCj := hC ⟨j.toNat, hjp⟩
                          have hspLe := (hsp hspF).2.2
                          have hsnLe := (hsn hsnF).2.2
                          have h0Le : (0 : Rat) ≤ f64ValRat sj := by
                            have := hsj.2.1; rwa [f64ValRat_zero] at this
                          have hmHiGe : f64ValRat sj ≤ f64ValRat mHi' := hmHi'.2.2
                          rw [getElem_eq_getD pb.lpWs 0#64 (by omega) rfl, hCj.2.1] at hspLe
                          rw [getElem_eq_getD pb.lnWs 0#64 (by omega) rfl,
                            hCj.2.2.2.1, f64ValRat_neg] at hsnLe
                          have hloLe' : f64ValRat out1.tmp_lo ≤ P.xtVec θ ⟨j.toNat, hjp⟩ := hloLe
                          have hhiGe' : P.xtVec θ ⟨j.toNat, hjp⟩ ≤ f64ValRat out1.tmp_hi := hhiGe
                          refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, hmHi'.1, by grind,
                            out1, hPres1, hf1, fun k hk1 hk2 => ?_⟩
                          rw [hj1] at hk2
                          by_cases hkj : k.val = j.toNat
                          · have h1 := hmx1.2.1; have h2 := hmx1.2.2; have h3 := hsj.2.2
                            rw [show k = ⟨j.toNat, hjp⟩ from Fin.ext hkj]
                            exact ⟨by grind, by grind⟩
                          · have hprev := hmBd k hk1 (by omega)
                            have h4 := hmHi'.2.1; exact ⟨by grind, by grind⟩
    · fsteps_nogrp; fcall hMulLo; rename_i twoGwLo hTwoGw
      fsteps_nogrp
      fjoin0_same
      · fsteps_nogrp; tactic => exact hPinf outL _ hPresL hfL
      fsteps_nogrp; fcall hMulHi; rename_i sqHi hSq
      fsteps_nogrp; fcall hDivHi; rename_i res hRes
      fsteps_nogrp
      tactic =>
        have hjEq : j.toNat = g1.toNat := by omega
        refine hQflat res outL _ hPresL hfL fun hresF => ?_
        have h2F := (f64IsFinite_iff_expMask twoGwLo).mpr (by assumption)
        have h2Pos : 0 < f64ValRat twoGwLo := (fcmpLeaf_gt_zero_iff h2F).mp (by assumption)
        have h2Le := (hTwoGw h2F).2.2; rw [f64ValRat_two', hgwV] at h2Le
        obtain ⟨hsqF, _, _, hdivLe⟩ := hRes hresF
        have hsqLe := (hSq hsqF).2.2
        have hdiv1 : ratSq (f64ValRat mHi) / f64ValRat twoGwLo ≤
            f64ValRat sqHi / f64ValRat twoGwLo :=
          rat_div_le_div_of_nonneg_right (by unfold ratSq; exact hsqLe) h2Pos
        exact elitist_pure_blockConj P gF (P.xtVec θ) hKindEl hgwPos hmNN
          (fun k hk1 hk2 => hmBd k (by omega) (by omega)) h2Pos h2Le (by grind)

private theorem csc_case3_gen_elitist_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindEl : P.gKind gF = .elitist) (hgwV : f64ValRat gw = P.gWeight gF)
    (hgwPos : 0 < P.gWeight gF) (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase3GenElitistSub probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi) mem := by
  unfold cscCase3GenElitistSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (_, j, ()) => j.toNat ≤ g1.toNat) (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J3a hJ3a => by sym => fsteps_nogrp; tactic => exact hg01)
    (fun J3a (sg, j, ()) hj3aLe ih3a => ?_)
  have hU3a := hf0; unfold CscGrpFlat at hU3a; simp only [hbetaNe, ↓reduceIte] at hU3a
  sym =>
    fsteps_nogrp
    · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
    · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv (ts := [i64, f64, f64])
          (fun (j, uMax, h2Hi, ()) ml => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
            f64IsFinite uMax = true ∧ 0 ≤ f64ValRat uMax ∧
            ∃ outL, OutPres out0 outL ∧
              CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
              (f64IsFinite h2Hi = true →
                ∃ u c : RVec P.p,
                  (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                    (u k).abs ≤ f64ValRat uMax) ∧
                  (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                    ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                      (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
                  rangeSum g0.toNat j.toNat c ≤ f64ValRat h2Hi))
          (fun (j, _, _, ()) _ => g1.toNat - j.toNat)
          (fun J3b hJ3b => by
            sym =>
              fsteps_nogrp
              tactic =>
                refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
                  by rw [f64ValRat_zero']; exact Rat.le_refl, out0, hPres0, hf0, fun _ =>
                  ⟨fun _ => 0, fun _ => 0, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, ?_⟩⟩
                rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl)
          (fun J3b (j, uMax, h2Hi, ()) ml ⟨hjGe, hjLe, huF, huNN, outL, hPresL, hfL, hH2Inv⟩
            ih3b => ?_)
        clear hf0 hU3a
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hjLt : j.toNat < g1.toNat := by assumption
              have hjp : j.toNat < P.p := by omega
              refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
                fun ok out1 m1 hPres1 hf1 hok => ?_
              cases ok
              · sym => fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
              obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
              have hU1 := hf1; unfold CscGrpFlat at hU1; simp only [hbetaNe, ↓reduceIte] at hU1
              sym =>
                fsteps_nogrp
                fjoin_same
                · fsteps_nogrp
                  ftactic =>
                    rename_i uj
                    fjoin_same (fun (uMax' : BitVec 64) =>
                      f64IsFinite uj = true → IvMaxSpec uMax (uj &&& ivAbsMask) uMax')
                    rotate_left
                    · set_option framecalc.normIdx false in
                      sym =>
                        fsteps
                        · tactic =>
                            intro _
                            exact absurd (by assumption) (not_abs_gt_expMask_of_finite huF)
                        · tactic =>
                            intro hujF
                            have habsF : f64IsFinite (uj &&& ivAbsMask) = true := by
                              rw [ivAbsMask]; rwa [f64IsFinite_fabs]
                            exact absurd (by assumption) (not_abs_gt_expMask_of_finite habsF)
                        · tactic =>
                            intro hujF
                            have habsF : f64IsFinite (uj &&& ivAbsMask) = true := by
                              rw [ivAbsMask]; rwa [f64IsFinite_fabs]
                            exact ⟨huF, Rat.le_refl, Rat.le_of_lt
                              ((fcmpLeaf_eq_rat_gt huF habsF).mp (by assumption))⟩
                        · tactic =>
                            intro hujF
                            have habsF : f64IsFinite (uj &&& ivAbsMask) = true := by
                              rw [ivAbsMask]; rwa [f64IsFinite_fabs]
                            exact ⟨habsF, f64_le_of_not_gt huF habsF (by assumption), Rat.le_refl⟩
                    rename_i huMax'
                    sym =>
                      fcall hSubLo; rename_i wLo hwLo
                      fsteps_nogrp; fcall hSubHi; rename_i wHi hwHi
                      fsteps_nogrp
                      ftactic =>
                        refine csc_coord_conj_grp_wp hCoord hf1 rfl hVal hjp fun cj hcj => ?_
                        sym =>
                          fsteps_nogrp
                          · fcall hAddHi; rename_i h2Hi' hAdd
                            fsteps_nogrp
                            · tactic =>
                                rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
                            · tactic =>
                                have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                have hcjF := (f64IsFinite_iff_expMask cj).mpr (by assumption)
                                obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
                                obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
                                obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
                                have hmSpec := huMax' hujF
                                have habsBd : (f64ValRat uj).abs ≤ f64ValRat uMax' := by
                                  have h := hmSpec.2.2; rw [ivAbsMask] at h
                                  rwa [f64ValRat_fabs] at h
                                refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, hmSpec.1,
                                  Rat.le_trans huNN hmSpec.2.1, out1, hPres1, hf1, ?_⟩
                                rw [hj1]
                                exact elitist_gen_step hjGe hjp hmSpec.2.1 habsBd hH2Inv
                                  (fun z hlo hhi =>
                                    hcjBd (P.xtVec θ ⟨j.toNat, hjp⟩ - f64ValRat uj) z
                                    (rat_sub_bracket_lo hwLoLe hloLe)
                                    (rat_sub_bracket_hi hwHiGe hhiGe) hlo hhi) hAdd
                          · tactic => exact hPinf out1 m1 hPres1 hf1
                · fsteps
          · fsteps_nogrp; fcall hMulLo; rename_i twoGwLo hTwoGw
            fsteps_nogrp
            fjoin0_same
            · fsteps_nogrp; tactic => exact hPinf outL _ hPresL hfL
            fsteps_nogrp; fcall hMulHi; rename_i sqHi hSq
            fsteps_nogrp; fcall hDivHi; rename_i h1Hi hDiv
            fsteps_nogrp; fcall hAddHi; rename_i res hAdd
            fsteps_nogrp
            tactic =>
              have hjEq : j.toNat = g1.toNat := by omega
              refine hQflat res outL _ hPresL hfL fun hresF => ?_
              have h2F := (f64IsFinite_iff_expMask twoGwLo).mpr (by assumption)
              have h2Pos : 0 < f64ValRat twoGwLo := (fcmpLeaf_gt_zero_iff h2F).mp (by assumption)
              have h2Le := (hTwoGw h2F).2.2; rw [f64ValRat_two', hgwV] at h2Le
              obtain ⟨hh1F, hh2F, haddLe⟩ := hAdd hresF
              obtain ⟨hsqF, _, _, hdivLe⟩ := hDiv hh1F
              have hsqLe := (hSq hsqF).2.2
              obtain ⟨u, c, hu, hc, hsum⟩ := hH2Inv hh2F
              rw [hg0Eq, hjEq, hg1Eq] at hsum
              have hdiv1 : ratSq (f64ValRat uMax) / f64ValRat twoGwLo ≤
                  f64ValRat sqHi / f64ValRat twoGwLo :=
                rat_div_le_div_of_nonneg_right (by unfold ratSq; exact hsqLe) h2Pos
              exact elitist_general_blockConj P gF (P.xtVec θ) u c hKindEl hgwPos huNN
                (fun k hk1 hk2 => hu k (by omega) (by omega))
                (fun k hk1 hk2 => hc k (by omega) (by omega)) h2Pos h2Le (by grind) hsum haddLe
    · tactic => exact hPinf out0 mem hPres0 hf0

/-! ## 4. Case 4 (Pure Group/SGL) & Case 5 (General Group/SGL) -/

private theorem csc_case4_pure_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hVal : ValidatedCscProb ps pb M P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase4PureSglSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi) mem := by
  unfold cscCase4PureSglSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hlpL := hVal.hlpL; have hlnL := hVal.hlnL; have hC := hVal.hC
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  refine wp_loop_inv (ts := [f64, i64])
    (fun (sqHi, j, ()) ml => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite sqHi = true →
          ∃ s : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
              0 ≤ s k ∧ P.xtVec θ k - P.lamPos k ≤ s k ∧ -P.xtVec θ k - P.lamNeg k ≤ s k) ∧
            rangeSum g0.toNat j.toNat (fun k => ratSq (s k)) ≤ f64ValRat sqHi))
    (fun (_, j, ()) _ => g1.toNat - j.toNat)
    (fun J4 hJ4 => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, out0, hPres0, hf0, fun _ =>
            ⟨fun _ => 0, fun _ h1 h2 => by omega, ?_⟩⟩
          rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl)
    (fun J4 (sqHi, j, ()) ml ⟨hjGe, hjLe, outL, hPresL, hfL, hSqInv⟩ ih4 => ?_)
  clear hf0
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : j.toNat < g1.toNat := by assumption
        have hjp : j.toNat < P.p := by omega
        refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
          fun ok out1 m1 hPres1 hf1 hok => ?_
        cases ok
        · sym => fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
        have hU1 := hf1; unfold CscGrpFlat at hU1
        sym =>
          fsteps_nogrp; fcall hSubHi; rename_i sp hsp
          fsteps_nogrp; fcall hSubHi; rename_i sn hsn
          fsteps_nogrp
          fjoin0_same
          · fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
          fsteps_nogrp
          ftactic =>
            have hspF := (f64IsFinite_iff_expMask sp).mpr (by assumption)
            have hsnF := (f64IsFinite_iff_expMask sn).mpr (by assumption)
            fjoin_same (fun (mx1 : BitVec 64) => IvMaxSpec sp sn mx1)
            rotate_left
            · set_option framecalc.normIdx false in
              sym =>
                fsteps
                · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite hspF)
                · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite hsnF)
                · tactic => exact ⟨hspF, Rat.le_refl, Rat.le_of_lt
                    ((fcmpLeaf_eq_rat_gt hspF hsnF).mp (by assumption))⟩
                · tactic => exact ⟨hsnF, f64_le_of_not_gt hspF hsnF (by assumption), Rat.le_refl⟩
            rename_i hmx1
            sym =>
              fsteps_nogrp
              ftactic =>
                fjoin_same (fun (sj : BitVec 64) => IvMaxSpec 0#64 mx1 sj)
                rotate_left
                · set_option framecalc.normIdx false in
                  sym =>
                    fsteps
                    · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite hmx1.1)
                    · tactic => exact ⟨f64IsFinite_zero, Rat.le_refl, Rat.le_of_lt
                        ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp (by assumption))⟩
                    · tactic => exact ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero
                        hmx1.1 (by assumption), Rat.le_refl⟩
                rename_i hsj
                sym =>
                  fsteps_nogrp; fcall hMulHi; rename_i sqj hMul
                  fsteps_nogrp; fcall hAddHi; rename_i sqHi' hAdd
                  fsteps_nogrp
                  · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
                  · tactic =>
                      have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                      have hCj := hC ⟨j.toNat, hjp⟩
                      have hspLe := (hsp hspF).2.2; have hsnLe := (hsn hsnF).2.2
                      rw [getElem_eq_getD pb.lpWs 0#64 (by omega) rfl, hCj.2.1] at hspLe
                      rw [getElem_eq_getD pb.lnWs 0#64 (by omega) rfl,
                        hCj.2.2.2.1, f64ValRat_neg] at hsnLe
                      have h0Le : (0 : Rat) ≤ f64ValRat sj := by
                        have := hsj.2.1; rwa [f64ValRat_zero] at this
                      have h1 := hmx1.2.1; have h2 := hmx1.2.2; have h3 := hsj.2.2
                      have hloLe' : f64ValRat out1.tmp_lo ≤ P.xtVec θ ⟨j.toNat, hjp⟩ := hloLe
                      have hhiGe' : P.xtVec θ ⟨j.toNat, hjp⟩ ≤ f64ValRat out1.tmp_hi := hhiGe
                      refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, out1, hPres1, hf1, ?_⟩
                      rw [hj1]
                      exact sq_sum_step hjGe hjp hSqInv ⟨h0Le, by grind, by grind⟩ hMul hAdd
    · fcall hSqrtHi; rename_i normHi hSqrt
      fsteps_nogrp
      fjoin0_same
      · fsteps_nogrp; tactic => exact hPinf outL _ hPresL hfL
      fsteps_nogrp
      tactic =>
        have hjEq : j.toNat = g1.toNat := by omega
        refine hQflat 0#64 outL _ hPresL hfL fun _ => ?_
        have hnormF := (f64IsFinite_iff_expMask normHi).mpr (by assumption)
        have hnormLe : f64ValRat normHi ≤ P.gWeight gF := by
          rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hnormF hgwF).mp (by assumption)
        obtain ⟨hsqF, _, hnormNN, hsqLe⟩ := hSqrt hnormF
        obtain ⟨s, hs, hsum⟩ := hSqInv hsqF
        rw [hg0Eq, hjEq, hg1Eq] at hsum
        exact groupSgl_pure_blockConj P gF (P.xtVec θ) s hKindSgl
          (fun k hk1 hk2 => hs k (by omega) (by omega)) hsum hnormNN hsqLe hnormLe

private theorem csc_case5_loop12_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 uOverDenHi scaleJ : BitVec 64} {useBetaDir : Bool}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mJ : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hJoin : CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
      betaWs thetaWs out0 R useBetaDir scaleJ mJ)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase5Loop12Sub probPtr betaPtr thetaPtr outPtr g0 g1 uOverDenHi useBetaDir
      scaleJ) mJ := by
  unfold cscCase5Loop12Sub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  rcases hJoin with ⟨outJ, u, hPresJ, hfJ, huNorm, huFalse, huTrue⟩
  refine wp_loop_inv (ts := [i64, f64])
    (fun (jF, h2Hi, ()) ml => g0.toNat ≤ jF.toNat ∧ jF.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite h2Hi = true →
          ∃ c : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jF.toNat →
              ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat jF.toNat c ≤ f64ValRat h2Hi))
    (fun (jF, _, ()) _ => g1.toNat - jF.toNat)
    (fun J12 hJ12 => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, outJ, hPresJ, hfJ, fun _ =>
            ⟨fun _ => 0, fun _ h1 h2 => by omega, ?_⟩⟩
          rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl)
    (fun J12 (jF, h2Hi, ()) ml ⟨hjGe, hjLe, outL, hPresL, hfL, hH2Inv⟩ ih12 => ?_)
  clear hfJ
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : jF.toNat < g1.toNat := by assumption
        have hjp : jF.toNat < P.p := by omega
        refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
          fun ok out1 m1 hPres1 hf1 hok => ?_
        cases ok
        · sym => fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
        have hU1 := hf1; unfold CscGrpFlat at hU1; simp only [hbetaNe, ↓reduceIte] at hU1
        sym =>
          fsteps_nogrp
          ftactic =>
            fjoin_same (fun (uj : BitVec 64) =>
              f64IsFinite uj = true → f64ValRat uj = u ⟨jF.toNat, hjp⟩)
            rotate_left
            · sym =>
                fsteps_nogrp
                · tactic =>
                    intro hujF
                    have hRel : floatResultRel .d
                        (UnpackedFloat.mul .binary64 (unpackFloat .d scaleJ)
                          (unpackFloat .d (betaWs[jF.toNat]'(by omega)))) r := by assumption
                    rw [getElem_eq_getD betaWs 0#64 (by omega) rfl] at hRel
                    exact huTrue (by assumption) ⟨jF.toNat, hjp⟩
                      (by dsimp only; omega) (by dsimp only; omega) r hRel hujF
                · tactic =>
                    intro _
                    rw [f64ValRat_zero', huFalse (by assumption) ⟨jF.toNat, hjp⟩
                      (by dsimp only; omega) (by dsimp only; omega)]
            rename_i hujEq
            sym =>
              fsteps_nogrp; fcall hSubLo; rename_i wLo hwLo
              fsteps_nogrp; fcall hSubHi; rename_i wHi hwHi
              fsteps_nogrp
              ftactic =>
                refine csc_coord_conj_grp_wp hCoord hf1 rfl hVal hjp fun cj hcj => ?_
                sym =>
                  fsteps_nogrp
                  · fcall hAddHi; rename_i h2Hi' hAdd
                    fsteps_nogrp
                    · tactic => rw [bv64_add1_toNat jF (by unfold bwenMaxDim at hpM; omega)]; omega
                    · tactic =>
                        have hj1 := bv64_add1_toNat jF (by unfold bwenMaxDim at hpM; omega)
                        have hcjF := (f64IsFinite_iff_expMask cj).mpr (by assumption)
                        obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
                        obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
                        obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
                        have huE := hujEq hujF
                        refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, out1, hPres1, hf1, ?_⟩
                        rw [hj1]
                        exact coord_sum_step (v := fun k => P.xtVec θ k - u k) hjGe hjp hH2Inv
                          (fun z hlo hhi => hcjBd (P.xtVec θ ⟨jF.toNat, hjp⟩ - u ⟨jF.toNat, hjp⟩) z
                            (huE ▸ rat_sub_bracket_lo hwLoLe hloLe)
                            (huE ▸ rat_sub_bracket_hi hwHiGe hhiGe) hlo hhi) hAdd
                  · tactic => exact hPinf out1 m1 hPres1 hf1
    · tactic =>
        have hjEq : jF.toNat = g1.toNat := by omega
        refine hQflat h2Hi outL _ hPresL hfL fun hfH => ?_
        obtain ⟨c, hc, hsum⟩ := hH2Inv hfH
        rw [hg0Eq, hjEq, hg1Eq] at hsum
        exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c hKindSgl huNorm
          (fun k hk1 hk2 => hc k (by omega) (by omega)) hsum

private theorem csc_case5a_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw bnorm2 j0 : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hT : fcmpLeaf .gt .d bnorm2 0#64 = true)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ → J5 xs mJ) :
    wp Γ Q X (cscCase5aSglSub betaPtr g0 g1 gw bnorm2 j0 (J5, ())) mem := by
  unfold cscCase5aSglSub
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  have hU50 := hf0; unfold CscGrpFlat at hU50; simp only [hbetaNe, ↓reduceIte] at hU50
  sym =>
    fsteps_nogrp
    fjoin_same
    · fsteps_nogrp
      fjoin_same
      · fsteps_nogrp
        ftactic =>
          rename_i jB scaleB triesB
          refine wp_loop_inv_same (ts := [i64, f64])
            (fun (jC, usqChk, ()) => g0.toNat ≤ jC.toNat ∧ jC.toNat ≤ g1.toNat ∧
              (f64IsFinite usqChk = true →
                rangeSum g0.toNat jC.toNat (fun k : Fin P.p =>
                  ratSq (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)))) ≤ f64ValRat usqChk))
            (fun (jC, _, ()) => g1.toNat - jC.toNat)
            (fun Jc hJc => by
              sym =>
                fsteps_nogrp
                tactic => refine ⟨Nat.le_refl _, hg01, fun _ => ?_⟩
                          rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl)
            (fun Jc (jC, usqChk, ()) ⟨hjGe, hjLe, hUsqInv⟩ ihC => ?_)
          sym =>
            fsteps_nogrp
            · fcall hMulHi; rename_i usqj hMul
              fsteps_nogrp; fcall hAddHi; rename_i usqChk' hAdd
              fsteps_nogrp
              · tactic => rw [bv64_add1_toNat jC (by unfold bwenMaxDim at hpM; omega)]; omega
              · tactic =>
                  have hjLt : jC.toNat < g1.toNat := by assumption
                  have hjp : jC.toNat < P.p := by omega
                  have hj1 := bv64_add1_toNat jC (by unfold bwenMaxDim at hpM; omega)
                  have hRel : floatResultRel .d
                      (UnpackedFloat.mul .binary64 (unpackFloat .d scaleB)
                        (unpackFloat .d (betaWs[jC.toNat]'(by omega)))) r := by assumption
                  rw [getElem_eq_getD betaWs 0#64 (by omega) rfl] at hRel
                  refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, ?_⟩
                  rw [hj1]; exact beta_dir_usq_step hjGe hjp hUsqInv hRel hMul hAdd
            · fcall hSqrtHi; rename_i unormChk hSqrt
              fsteps_nogrp
              fjoin_same (fun (scaleOut : BitVec 64) =>
                CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
                  betaWs thetaWs out0 R true scaleOut mem)
              · fsteps_nogrp; tactic => rw [hT]; exact by assumption
              · fsteps
                · tactic =>
                    have hjEq : jC.toNat = g1.toNat := by omega
                    have hunF := (f64IsFinite_iff_expMask unormChk).mpr (by assumption)
                    have hunLe : f64ValRat unormChk ≤ P.gWeight gF := by
                      rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hunF hgwF).mp (by assumption)
                    rw [hg0Eq, hjEq, hg1Eq] at hUsqInv
                    exact csc_case5_join_beta_ok hPres0 hf0 hUsqInv hSqrt hunF hunLe
                · tactic => exact csc_case5_join_zero true hPres0 hf0
                · tactic => exact csc_case5_join_zero true hPres0 hf0
      · ftactic =>
          refine wp_loop_inv_same (ts := [i64, f64, i32])
            (fun (_, _, tries, ()) => tries.toNat ≤ 6) (fun (_, _, tries, ()) => 6 - tries.toNat)
            (fun Jtr hJtr => by sym => fsteps_nogrp; tactic => decide)
            (fun Jtr (jT, scaleT, tries, ()) htrLe ihtr => ?_)
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_loop_inv_same (ts := [i64, f64])
                  (fun (jI, _, ()) => jI.toNat ≤ g1.toNat) (fun (jI, _, ()) => g1.toNat - jI.toNat)
                  (fun Ji hJi => by sym => fsteps_nogrp; tactic => exact hg01)
                  (fun Ji (jI, usqI, ()) hjILe ihI => ?_)
                sym =>
                  fsteps_nogrp
                  · fcall hMulHi; fsteps_nogrp; fcall hAddHi
                    fsteps_nogrp
                    · tactic => rw [bv64_add1_toNat jI (by unfold bwenMaxDim at hpM; omega)]; omega
                    · tactic => rw [bv64_add1_toNat jI (by unfold bwenMaxDim at hpM; omega)]; omega
                  · fcall hSqrtHi
                    fsteps_nogrp
                    fjoin0_same
                    · fsteps_nogrp; fcall hDivLo; fsteps_nogrp; fcall hMulLo
                      fsteps_nogrp; fcall hDn
                      fsteps_nogrp
                      · tactic =>
                          have htLt : tries.toNat < 6 := by assumption
                          have ht1 : (tries + 1).toNat = tries.toNat + 1 := by wnf_omega
                          rw [ht1]; omega
                      · tactic =>
                          have htLt : tries.toNat < 6 := by assumption
                          have ht1 : (tries + 1).toNat = tries.toNat + 1 := by wnf_omega
                          rw [ht1]; omega
                    · fsteps_nogrp
    · fsteps

private theorem csc_case5b_fused_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi scaleS : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5b : Cont [i64, f64]} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaNe : betaPtr ≠ 0#64)
    (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPresL : OutPres out0 outL)
    (hfL : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hJ5b : ∀ (xs : Tup Val [i64, f64]) (mOut : Mem 64),
      CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R false xs.2.1 mOut → J5b xs mOut) :
    wp Γ Q X (cscCase5bFusedSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi (J5b, ()) scaleS)
      ml := by
  unfold cscCase5bFusedSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hlpL := hVal.hlpL; have hlnL := hVal.hlnL
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  refine wp_loop_inv (ts := [i64, f64, f64])
    (fun (jT, usqC, h2T, ()) m2 => g0.toNat ≤ jT.toNat ∧ jT.toNat ≤ g1.toNat ∧
      ∃ out2, OutPres out0 out2 ∧
        CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out2 R m2 ∧
        (f64IsFinite usqC = true → f64IsFinite h2T = true →
          ∃ u c : RVec P.p,
            rangeSum g0.toNat jT.toNat (fun k => ratSq (u k)) ≤ f64ValRat usqC ∧
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jT.toNat →
              ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat jT.toNat c ≤ f64ValRat h2T))
    (fun (jT, _, _, ()) _ => g1.toNat - jT.toNat)
    (fun Jt hJt => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, outL, hPresL, hfL, fun _ _ =>
            ⟨fun _ => 0, fun _ => 0, ?_, fun _ h1 h2 => by omega, ?_⟩⟩
          · rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
          · rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl)
    (fun Jt (jT, usqC, h2T, ()) m2 ⟨hjGe, hjLe, out2, hPres2, hf2, hFusedInv⟩ ihT => ?_)
  clear hfL
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : jT.toNat < g1.toNat := by assumption
        have hjp : jT.toNat < P.p := by omega
        refine csc_dot_grp_wp hDot hPres2 hf2 rfl hVal hthetaL hjp hCtx
          fun ok out3 m3 hPres3 hf3 hok => ?_
        cases ok
        · sym => fsteps_nogrp; tactic => exact hPinf out3 m3 hPres3 hf3
        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
        have hU3 := hf3; unfold CscGrpFlat at hU3; simp only [hbetaNe, ↓reduceIte] at hU3
        sym =>
          fsteps_nogrp
          fjoin_same
          · fsteps_nogrp; fcall hMulHi; rename_i usqj hMulU
            fsteps_nogrp; fcall hAddHi; rename_i usqC' hAddU
            fsteps_nogrp; fcall hSubLo; rename_i wLo hwLo
            fsteps_nogrp; fcall hSubHi; rename_i wHi hwHi
            fsteps_nogrp
            ftactic =>
              refine csc_coord_conj_grp_wp hCoord hf3 rfl hVal hjp fun cj hcj => ?_
              sym =>
                fsteps_nogrp; fcall hAddHi; rename_i h2T' hAddH
                fsteps_nogrp
                · tactic => rw [bv64_add1_toNat jT (by unfold bwenMaxDim at hpM; omega)]; omega
                · tactic =>
                    have hj1 := bv64_add1_toNat jT (by unfold bwenMaxDim at hpM; omega)
                    refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, out3, hPres3, hf3, ?_⟩
                    rw [hj1]
                    exact fused_sgl_step hjGe hjp hFusedInv hMulU hAddU
                      (fun hcjF z hlo hhi => by
                        obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
                        obtain ⟨_, _, hwLoLe⟩ := hwLo hwLoF
                        obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
                        exact hcjBd _ z (rat_sub_bracket_lo hwLoLe hloLe)
                          (rat_sub_bracket_hi hwHiGe hhiGe) hlo hhi) hAddH
          · fsteps
    · fcall hSqrtHi; rename_i unormChk hSqrt
      fsteps_nogrp
      · fsteps
        · tactic =>
            have hjEq : jT.toNat = g1.toNat := by omega
            refine hQflat h2T out2 _ hPres2 hf2 fun hh2F => ?_
            have hunF := (f64IsFinite_iff_expMask unormChk).mpr (by assumption)
            have hunLe : f64ValRat unormChk ≤ P.gWeight gF := by
              rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hunF hgwF).mp (by assumption)
            obtain ⟨husqF, _, hunNN, husqLe⟩ := hSqrt hunF
            obtain ⟨u, c, husq, hc, hsum⟩ := hFusedInv husqF hh2F
            rw [hg0Eq, hjEq, hg1Eq] at husq hsum
            have hsqGw := ratSq_le_of_le_nonneg hunNN hunLe
            exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c hKindSgl
              (Rat.le_trans husq (Rat.le_trans husqLe hsqGw))
              (fun k hk1 hk2 => hc k (by omega) (by omega)) hsum
        · tactic => exact hPinf out2 _ hPres2 hf2
      · tactic => exact csc_case5_join_zero false hPres2 hf2
      · tactic => exact csc_case5_join_zero false hPres2 hf2

private theorem csc_case5b_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi bnorm2 : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaNe : betaPtr ≠ 0#64)
    (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hF : fcmpLeaf .gt .d bnorm2 0#64 = false)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ → J5 xs mJ) :
    wp Γ Q X (cscCase5bSglSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi (J5, ())) mem := by
  unfold cscCase5bSglSub
  have hpM := P.hp.2; have hlpL := hVal.hlpL; have hlnL := hVal.hlnL
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  refine wp_loop_inv (ts := [i64, f64])
    (fun (jS, _, ()) ml => jS.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml)
    (fun (jS, _, ()) _ => g1.toNat - jS.toNat)
    (fun Js hJs => by sym => fsteps_nogrp; tactic => exact ⟨hg01, out0, hPres0, hf0⟩)
    (fun Js (jS, smSq, ()) ml ⟨hjSLe, outL, hPresL, hfL⟩ ihS => ?_)
  clear hf0
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : jS.toNat < g1.toNat := by assumption
        have hjp : jS.toNat < P.p := by omega
        refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
          fun ok out1 m1 hPres1 hf1 _ => ?_
        cases ok
        · sym => fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
        have hU1 := hf1; unfold CscGrpFlat at hU1; simp only [hbetaNe, ↓reduceIte] at hU1
        sym =>
          fsteps_nogrp
          fjoin_same
          · fsteps_nogrp; fcall hMulHi; fsteps_nogrp; fcall hAddHi
            fsteps_nogrp
            · tactic => rw [bv64_add1_toNat jS (by unfold bwenMaxDim at hpM; omega)]; omega
            · tactic =>
                have hj1 := bv64_add1_toNat jS (by unfold bwenMaxDim at hpM; omega)
                exact ⟨by rw [hj1]; omega, out1, hPres1, hf1⟩
          · fsteps
    · fcall hSqrtHi
      fsteps_nogrp
      fjoin (fun (_, scaleOut, _) mOut =>
        CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
          betaWs thetaWs out0 R false scaleOut mOut)
      · fsteps_nogrp; tactic => rw [hF]; exact by assumption
      · fsteps_nogrp
        · fjoin_same
          · ftactic =>
              fsplit_wp (csc_case5b_fused_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hDot hCoord
                hVal hbetaNe hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV hCtx hPresL hfL hQflat hPinf)
              assumption
          · fsteps_nogrp; fcall hDivLo; fsteps_nogrp; fcall hDn; fsteps
        · tactic => exact csc_case5_join_zero false hPresL hfL
        · tactic => exact csc_case5_join_zero false hPresL hfL

private theorem csc_case5_gen_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase5GenSglSub probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi) mem := by
  unfold cscCase5GenSglSub
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (_, j, ()) => j.toNat ≤ g1.toNat) (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J50 hJ50 => by sym => fsteps_nogrp; tactic => exact hg01)
    (fun J50 (bnorm2, j, ()) hj50Le ih50 => ?_)
  have hU50 := hf0; unfold CscGrpFlat at hU50; simp only [hbetaNe, ↓reduceIte] at hU50
  sym =>
    fsteps_nogrp
    · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
    · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
    ftactic =>
      fjoin (fun (jJ, scaleJ, _) mJ =>
        CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
          betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) scaleJ mJ)
      · rename_i mJ hJ5
        fsplit_wp (csc_case5_loop12_wp hAddHi hSubLo hSubHi hDot hCoord hVal
          hbetaNe hbetaLen hthetaL hg0Eq hg1Eq hKindSgl hCtx hJ5 hQflat hPinf)
      · sym =>
          fstep
          · ftactic =>
              fsplit_wp (csc_case5a_sgl_wp (bnorm2 := bnorm2) hDn hAddHi hMulLo hMulHi
                hDivLo hSqrtHi hbetaNe hbetaLen hg0Eq hg1Eq hgwF hgwV (by assumption) hPres0 hf0)
              · assumption
              · assumption
          · ftactic =>
              fsplit_wp (csc_case5b_sgl_wp hDn hAddHi hSubLo hSubHi hMulHi hDivLo hSqrtHi
                hDot hCoord hVal hbetaNe hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV (by assumption)
                hCtx hPres0 hf0 hQflat hPinf)
              · assumption
              · assumption

/-! ## 5. Top-Level `bwen_csc_group_conj_hi_wp` -/

private theorem csc_grp_getters_flat {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hf : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx, ps.pVals, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      Shield (array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
        array64 ps.pVals pb.valsWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
          outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
        array64 thetaPtr thetaWs ⋆ R)) m := by
  unfold CscGrpFlat CscGrpRest Shield at hf
  unfold Shield
  simp only [hne, ↓reduceIte] at hf
  exact sep_cast hf (by fperm)

private theorem csc_grp_dispatch_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hPure : Γ.Has "bwen_csc_group_is_pure" bwenCscGroupIsPureSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaPtr ≠ 0#64 → betaWs.length = P.p)
    (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind gF))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscGrpDispatchSub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 kd gw) mem := by
  unfold cscGrpDispatchSub
  have hPn := hVal.hn; have hnM := P.hn.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  sym =>
    fsteps_nogrp; fcall hMulHi; rename_i kuHi hkuHi
    fsteps_nogrp; fcall hMulHi; rename_i twoKuHi h2kuHi
    fsteps_nogrp; fcall hSubLo; rename_i denomLo hdenLo
    fsteps_nogrp
    fjoin0_same
    · fsteps_nogrp; tactic => exact hPinf out0 mem hPres0 hf0
    fsteps_nogrp; fcall hDivHi; rename_i uOverDenHi huDiv
    fsteps_nogrp
    · ftactic =>
        have hdenF := (f64IsFinite_iff_expMask denomLo).mpr (by assumption)
        have hdenPos : 0 < f64ValRat denomLo := (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
        have huF := (f64IsFinite_iff_expMask uOverDenHi).mpr (by assumption)
        have hCtx : CscDotDenomCtx P.n uOverDenHi := by
          obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
          obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
          obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
          obtain ⟨_, _, _, huLe⟩ := huDiv huF
          have hn1Bv : (ps.n + 1).toNat = P.n + 1 := by
            have h := bv64_add1_toNat ps.n (by unfold bwenMaxDim at hnM; omega); omega
          have hkfEx := uitofp64_exact_lt_2_53 (P.n + 1) (by unfold bwenMaxDim at hnM; omega)
          rw [show f64ValRat (4607182418800017408 : BitVec 64) = 1 from f64ValRat_one] at hdenLe
          rw [f64ValRat_two'] at h2kuLe
          rw [show f64ValRat (4368491638549381120 : BitVec 64) = u64 from f64ValRat_u64]
            at hkuLe huLe
          change f64ValRat (f64OfInt ((ps.n + 1).toNat : Int)) * u64 ≤ _ at hkuLe
          rw [hn1Bv, hkfEx.2] at hkuLe
          exact ⟨kuHi, twoKuHi, denomLo, hdenPos, hkuLe, h2kuLe, hdenLe, huF, huLe⟩
        have ⟨hElIff, hSglIff, hBwOf⟩ := bwen_gkind_decode_cases hkdDec
        fjoin0_same (P.gKind gF = .bwen ∨ P.gWeight gF = 0)
        · rename_i hBw
          fsplit_wp (csc_case1_bwen_wp hAddHi hDot hCoord hVal hthetaL hg0Eq hg1Eq hBw hCtx
            hPres0 hf0 hQflat hPinf)
        · sym =>
            fsteps_nogrp
            · tactic =>
                have hkd0 : kd = 0#32 := by assumption
                left; exact hBwOf (by rw [hkd0]; decide) (by rw [hkd0]; decide)
            · tactic =>
                right; rw [← hgwV]; exact (fcmpLeaf_eq_zero_iff hgwF).mp (by assumption)
            · ftactic =>
                have hgwPos : 0 < P.gWeight gF := by
                  have hne0 : f64ValRat gw ≠ 0 := fun h0 => by
                    have h1 := (fcmpLeaf_eq_zero_iff hgwF).mpr h0
                    have hf : fcmpLeaf .eq .d gw 0#64 = false := by assumption
                    exact Bool.false_ne_true (hf.symm.trans h1)
                  have := P.hgWeight gF; rw [← hgwV] at this; grind
                have hkdNe0 : kd ≠ 0#32 := by assumption
                refine head_wp_call (vs := (probPtr, g0, g1, ())) rfl
                  (hPure (probPtr, g0, g1, ()) mem _ X
                    ⟨ps, pb, M, P,
                      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R,
                      sep_cast (mem_of_cscGrpFlat hf0) (by fperm), hVal,
                      by omega, by omega, fun isPure _ => ?_⟩)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hKindEl := hElIff.mp (by assumption)
                      fjoin0_same
                      · fsplit_wp (csc_case2_pure_elitist_wp hSubHi hMulLo hMulHi hDivHi hDot
                          hVal hthetaL hg0Eq hg1Eq hKindEl hgwV hgwPos hCtx hPres0 hf0
                          hQflat hPinf)
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hbetaNe : betaPtr ≠ 0#64 := by assumption
                            fsplit_wp (csc_case3_gen_elitist_wp hAddHi hSubLo hSubHi hMulLo
                              hMulHi hDivHi hDot hCoord hVal hbetaNe (hbetaL hbetaNe) hthetaL
                              hg0Eq hg1Eq hKindEl hgwV hgwPos hCtx hPres0 hf0 hQflat hPinf)
                  · ftactic =>
                      have hkdNe1 : kd ≠ 1#32 := by assumption
                      have hKindSgl : P.gKind gF = .groupSgl := by
                        by_cases h2 : kd = 2#32
                        · exact hSglIff.mp h2
                        · have hbw := hBwOf hkdNe1 h2
                          have h0 : kd = 0#32 := by
                            unfold decodeBlockKind at hkdDec
                            rw [hbw] at hkdDec
                            match h : kd.toNat with
                            | 0 => exact BitVec.eq_of_toNat_eq h
                            | 1 => exfalso; exact hkdNe1 (BitVec.eq_of_toNat_eq h)
                            | 2 => exfalso; exact h2 (BitVec.eq_of_toNat_eq h)
                            | _ + 3 => rw [h] at hkdDec; cases hkdDec
                          exact absurd h0 hkdNe0
                      fjoin0_same
                      · fsplit_wp (csc_case4_pure_sgl_wp hAddHi hSubHi hMulHi hSqrtHi hDot
                          hVal hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV hCtx hPres0 hf0
                          hQflat hPinf)
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hbetaNe : betaPtr ≠ 0#64 := by assumption
                            fsplit_wp (csc_case5_gen_sgl_wp hDn hAddHi hSubLo hSubHi hMulLo
                              hMulHi hDivLo hSqrtHi hDot hCoord hVal hbetaNe (hbetaL hbetaNe)
                              hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV hCtx hPres0 hf0
                              hQflat hPinf)
    · tactic => exact hPinf out0 mem hPres0 hf0

public theorem bwen_csc_group_conj_hi_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hPure : Γ.Has "bwen_csc_group_is_pure" bwenCscGroupIsPureSpec) :
    ∀ xs m Q X, bwenCscGroupConjHiSpec xs m Q X →
      Func.wp Γ bwen_csc_group_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, M, P, betaWs, thetaWs, out0, R, hm, hVal, hbetaL, hthetaL, hg, hQ⟩
  unfold Func.wp bwen_csc_group_conj_hi_body
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hPres0 : OutPres out0 out0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hf0 : CscGrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem :=
    cscGrpFlat_of_mem hm
  have hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R :=
    fun r outL ml hP hf hFin => hQ r outL ml
      ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2,
       mem_of_cscGrpFlat hf⟩ hFin
  have hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R :=
    fun outL ml hP hf => hQflat ivPInfBits outL ml hP hf
      (fun h => by rw [f64IsFinite_pinf] at h; cases h)
  have hU0 := hf0; unfold CscGrpFlat at hU0
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      fjoin_same (fun (g0 : BitVec 64) => g0.toNat = P.g0 gF)
      · rename_i g0 hg0Eq
        sym =>
          fsteps_nogrp
          ftactic =>
            fjoin_same (fun (g1 : BitVec 64) => g1.toNat = P.g1 gF)
            · rename_i g1 hg1Eq
              sym =>
                fsteps_nogrp
                ftactic =>
                  fjoin_same (fun (kd : BitVec 32) => decodeBlockKind kd.toNat = some (P.gKind gF))
                  · rename_i kd hkdDec
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        fjoin_same (fun (gw : BitVec 64) =>
                          f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
                        · rename_i gw hgwF hgwV
                          fsplit_wp (csc_grp_dispatch_wp hDn hAddHi hSubLo hSubHi hMulLo hMulHi
                            hDivLo hDivHi hSqrtHi hDot hCoord hPure hVal hbetaL hthetaL
                            hg0Eq hg1Eq hkdDec hgwF hgwV hPres0 hf0 hQflat hPinf)
                        · by_cases hng0 : ps.nGroups = 0#64
                          · sym =>
                              fsteps
                              tactic =>
                                refine ⟨f64IsFinite_zero, ?_⟩
                                rw [f64ValRat_zero', ((cscValid_grp_kind_w hVal hg).1 hng0).2]
                          · have hG := (cscValid_grp_kind_w hVal hg).2 hng0
                            have hmG := csc_grp_getters_flat hf0 hng0; clear hU0
                            sym =>
                              fsteps
                              tactic =>
                                rw [getElem_eq_getD pb.gWws 0#64
                                  (i := g.toNat) (j := g.toNat) (by omega) rfl]
                                exact ⟨hG.2.2.2.1, hG.2.2.2.2⟩
                  · by_cases hng0 : ps.nGroups = 0#64
                    · sym => fsteps; tactic => rw [((cscValid_grp_kind_w hVal hg).1 hng0).1]; rfl
                    · have hG := (cscValid_grp_kind_w hVal hg).2 hng0
                      have hmG := csc_grp_getters_flat hf0 hng0; clear hU0
                      sym =>
                        fsteps
                        tactic =>
                          rw [getElem_eq_getD pb.gKindWs 0#32
                            (i := g.toNat) (j := g.toNat) (by omega) rfl]
                          exact hG.2.2.1
            · by_cases hng0 : ps.nGroups = 0#64
              · sym => fsteps; tactic => exact (cscValid_grp_g1 hVal hg).1 hng0
              · have hG := (cscValid_grp_g1 hVal hg).2 hng0
                have hmG := csc_grp_getters_flat hf0 hng0; clear hU0
                sym =>
                  fsteps
                  tactic =>
                    rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32
                      (i := g.toNat + 1) (j := g.toNat + 1) (by omega) rfl]; exact hG.2
      · by_cases hng0 : ps.nGroups = 0#64
        · sym => fsteps; tactic => exact (cscValid_grp_g0 hVal hg).1 hng0
        · have hG := (cscValid_grp_g0 hVal hg).2 hng0
          have hmG := csc_grp_getters_flat hf0 hng0; clear hU0
          sym =>
            fsteps
            tactic =>
              rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32
                (i := g.toNat) (j := g.toNat) (by omega) rfl]; exact hG.2

#assert_std3 bwen_csc_group_conj_hi_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Csc.GroupConjHi
