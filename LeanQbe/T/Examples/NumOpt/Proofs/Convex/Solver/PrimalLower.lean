/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath

/-!
# `NumOpt.Proofs.Solver.PrimalLower`: Verified WP Proof for `bwen_vsolv_primal_lower` (`<= std3`)

Verifies `bwen_vsolv_primal_lower` (`bwen_verified_solver.h:190-375`) with zero `sorry`:
1. Reuses the sparse-residual Rump invariants and `primalResRowState_rump_lower` exported by
   `Proofs/PrimalResMath.lean` across the single-way inner row loop (`k < n`).
2. Pure subnormal-safe nonnegative-clamped lower-bound step lemmas for the fit term, asymmetric L1,
   quadratic `rho`, `ELITIST` block penalty, and zero-Real `GROUP_SGL` block penalty via
   `f64_sqrt_lo` + `rat_le_of_ratSq_le_of_nonneg`.
3. Full FrameCalc WP theorem `bwen_vsolv_primal_lower_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrimalLower

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore.Kit (bv64_addr_idx bv64_addr_idx4
  eq_of_le_of_not_ult list_lt lt_pow64_sub1_of_lt_dim nat_sub_succ_lt r_add_le r_le_add_r r_tr
  store_array64_f64 wp_jnz_split)

/-! ## 1. Pure Fit-Term & Block-Penalty Lower-Bound Helpers -/

private theorem primalFitRow_rump_lower_step {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnzMax : nnz + 1 < 2 ^ 51)
    {rBit aBit coeff_hi eta_term_hi ca err_i rAbsLo : BitVec 64} {exactR : Rat}
    (hRow : PrimalResRowState rBit aBit nnz exactR)
    (hCoeffs : PrimalRumpCoeffs nnz coeff_hi eta_term_hi)
    (hrF : f64IsFinite rBit = true) (haF : f64IsFinite aBit = true)
    (hca : f64IsFinite ca = true → f64IsFinite coeff_hi = true ∧ f64IsFinite aBit = true ∧
      f64ValRat coeff_hi * f64ValRat aBit ≤ f64ValRat ca)
    (herr : f64IsFinite err_i = true → f64IsFinite ca = true ∧ f64IsFinite eta_term_hi = true ∧
      f64ValRat ca + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : f64IsFinite rAbsLo = true → f64IsFinite (rBit &&& ivAbsMask) = true ∧
      f64IsFinite err_i = true ∧
      f64ValRat rAbsLo ≤ f64ValRat (rBit &&& ivAbsMask) - f64ValRat err_i)
    (hrAbsF : f64IsFinite rAbsLo = true) :
    0 ≤ f64ValRat rAbsLo → ratSq (f64ValRat rAbsLo) ≤ ratSq exactR := by
  obtain ⟨ku_hi, two_ku_hi, denom_lo, hdenPos, hku, h2ku, hden, hcoeff, heta⟩ :=
    hCoeffs (Nat.lt_of_lt_of_le (by decide) hnnz1)
  obtain ⟨_, herrF, hrabsLe⟩ := hrabs hrAbsF
  obtain ⟨hcaF, hetaF, herrLe⟩ := herr herrF
  obtain ⟨hcoeffF, _, hcaLe⟩ := hca hcaF
  rw [ivAbsMask, f64ValRat_fabs] at hrabsLe
  exact (primalResRowState_rump_lower hnnz1 hnnzMax hRow hrF haF hku h2ku hden hdenPos
    (hcoeff hcoeffF) (heta hetaF) (r_tr (Rat.add_le_add_right.mpr hcaLe) herrLe) hrabsLe).2

private theorem primalFit_acc_lower_step {P : UnifiedProb} {β : RVec P.p} {i : Nat} (hi : i < P.n)
    {r2Old rAbsLo sq r2New : BitVec 64}
    (hPrev : f64ValRat r2Old ≤ rangeSum 0 i (fun k => ratSq (P.res β k)))
    (hRow : 0 ≤ f64ValRat rAbsLo → ratSq (f64ValRat rAbsLo) ≤ ratSq (P.res β ⟨i, hi⟩))
    (hrAbsPos : 0 < f64ValRat rAbsLo)
    (hsq : f64IsFinite sq = true → f64IsFinite rAbsLo = true ∧ f64IsFinite rAbsLo = true ∧
      f64ValRat sq ≤ f64ValRat rAbsLo * f64ValRat rAbsLo)
    (hadd : f64IsFinite r2New = true → f64IsFinite r2Old = true ∧ f64IsFinite sq = true ∧
      f64ValRat r2New ≤ f64ValRat r2Old + f64ValRat sq)
    (hNewF : f64IsFinite r2New = true) :
    f64ValRat r2New ≤ rangeSum 0 (i + 1) (fun k => ratSq (P.res β k)) := by
  obtain ⟨_, hsqF, haddLe⟩ := hadd hNewF
  obtain ⟨_, _, hsqLe⟩ := hsq hsqF
  have h2 := hRow (Rat.le_of_lt hrAbsPos)
  have hsqLe' : f64ValRat sq ≤ ratSq (f64ValRat rAbsLo) := hsqLe
  rw [rangeSum_step (Nat.zero_le i) hi]
  exact r_tr haddLe (r_add_le hPrev (r_tr hsqLe' h2))

private theorem primalFit_acc_skip_step {P : UnifiedProb} {β : RVec P.p} {i : Nat} (hi : i < P.n)
    {r2Old : BitVec 64}
    (hPrev : f64ValRat r2Old ≤ rangeSum 0 i (fun k => ratSq (P.res β k))) :
    f64ValRat r2Old ≤ rangeSum 0 (i + 1) (fun k => ratSq (P.res β k)) := by
  rw [rangeSum_step (Nat.zero_le i) hi]
  exact r_tr hPrev (r_le_add_r (ratSq_nonneg (P.res β ⟨i, hi⟩)))

private theorem primalFit_acc_zero_step {P : UnifiedProb} {β : RVec P.p} {i : Nat} :
    f64ValRat 0#64 ≤ rangeSum 0 (i + 1) (fun k => ratSq (P.res β k)) := by
  rw [f64ValRat_zero]
  exact rangeSum_nonneg fun k _ _ => ratSq_nonneg (P.res β k)

private theorem primalFit_lower_finish {P : UnifiedProb} {β : RVec P.p} {r2_lo fit_lo : BitVec 64}
    (hr2Inv : f64ValRat r2_lo ≤ rangeSum 0 P.n (fun k => ratSq (P.res β k)))
    (hfitLo : f64IsFinite fit_lo = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite r2_lo = true ∧
      f64ValRat fit_lo ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat r2_lo)
    (hfitF : f64IsFinite fit_lo = true) :
    f64ValRat fit_lo ≤ (1 / 2) * normSq (P.res β) := by
  obtain ⟨_, _, hmulLe⟩ := hfitLo hfitF
  rw [rangeSum_full] at hr2Inv
  rw [f64ValRat_half] at hmulLe
  unfold normSq
  exact r_tr hmulLe (Rat.mul_le_mul_of_nonneg_left hr2Inv (rat_div_nonneg (by decide) (by decide)))

private theorem primalFit_lower_zero {P : UnifiedProb} {β : RVec P.p} :
    f64ValRat 0#64 ≤ (1 / 2) * normSq (P.res β) := by
  rw [f64ValRat_zero]
  have hnn : 0 ≤ normSq (P.res β) := finSum_nonneg fun k => ratSq_nonneg (P.res β k)
  exact Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) hnn

private theorem penCoord_l1_nonneg (P : UnifiedProb) (β : RVec P.p) (c : Fin P.p) :
    0 ≤ P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c) := by
  have hp : 0 ≤ ratPosPart (β c) := by
    unfold ratPosPart
    by_cases h : 0 ≤ β c
    · simp only [h]; exact h
    · simp only [h, ↓reduceIte]; exact Rat.le_refl
  have hn : 0 ≤ ratNegPart (β c) := by
    unfold ratNegPart
    by_cases h : β c ≤ 0
    · simp only [h, ↓reduceIte]
      have h1 := Rat.add_le_add_right (c := -(β c)) |>.mpr h
      rw [Rat.add_neg_cancel, Rat.zero_add] at h1; exact h1
    · simp only [h, ↓reduceIte]; exact Rat.le_refl
  have h1 := Rat.mul_nonneg (P.hlamPos c) hp
  have h2 := Rat.mul_nonneg (P.hlamNeg c) hn
  rw [← Rat.add_zero 0]; exact r_add_le h1 h2

private theorem penCoord_rho_nonneg (P : UnifiedProb) (β : RVec P.p) (c : Fin P.p) :
    0 ≤ (P.rho c / 2) * ratSq (β c) :=
  Rat.mul_nonneg (rat_div_nonneg (P.hrho c) (by decide)) (ratSq_nonneg (β c))

private theorem primalCoordL1_lower_pos {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {lpBit bjBit prod reg0 reg1 : BitVec 64}
    (hbPos : 0 < f64ValRat bjBit) (hbEq : f64ValRat bjBit = β c)
    (hlpEq : f64ValRat lpBit = P.lamPos c)
    (hprod : f64IsFinite prod = true → f64IsFinite lpBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat prod ≤ f64ValRat lpBit * f64ValRat bjBit)
    (hadd : f64IsFinite reg1 = true → f64IsFinite reg0 = true ∧ f64IsFinite prod = true ∧
      f64ValRat reg1 ≤ f64ValRat reg0 + f64ValRat prod)
    (h1F : f64IsFinite reg1 = true) :
    f64ValRat reg1 ≤
      f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) := by
  obtain ⟨_, hpF, haddLe⟩ := hadd h1F
  obtain ⟨_, _, hpLe⟩ := hprod hpF
  rw [hlpEq, hbEq] at hpLe
  rw [hbEq] at hbPos
  unfold ratPosPart ratNegPart
  have h1 : 0 ≤ β c := Rat.le_of_lt hbPos
  have h2 : ¬(β c ≤ 0) := Rat.not_le.mpr hbPos
  simp only [h1, h2, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
  exact r_tr haddLe (Rat.add_le_add_left.mpr hpLe)

private theorem primalCoordL1_lower_neg {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {lnBit bjBit prod reg0 reg1 : BitVec 64}
    (hbNeg : f64ValRat bjBit < 0) (hbEq : f64ValRat bjBit = β c)
    (hlnEq : f64ValRat lnBit = P.lamNeg c)
    (hprod : f64IsFinite prod = true →
      f64IsFinite lnBit = true ∧ f64IsFinite (bjBit ^^^ 0x8000000000000000#64) = true ∧
      f64ValRat prod ≤ f64ValRat lnBit * f64ValRat (bjBit ^^^ 0x8000000000000000#64))
    (hadd : f64IsFinite reg1 = true → f64IsFinite reg0 = true ∧ f64IsFinite prod = true ∧
      f64ValRat reg1 ≤ f64ValRat reg0 + f64ValRat prod)
    (h1F : f64IsFinite reg1 = true) :
    f64ValRat reg1 ≤
      f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) := by
  obtain ⟨_, hpF, haddLe⟩ := hadd h1F
  obtain ⟨_, _, hpLe⟩ := hprod hpF
  rw [f64ValRat_neg, hlnEq, hbEq] at hpLe
  rw [hbEq] at hbNeg
  unfold ratPosPart ratNegPart
  have h1 : ¬(0 ≤ β c) := Rat.not_le.mpr hbNeg
  have h2 : β c ≤ 0 := Rat.le_of_lt hbNeg
  simp only [h1, h2, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
  exact r_tr haddLe (Rat.add_le_add_left.mpr hpLe)

private theorem primalCoordL1_lower_skip {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {reg0 : BitVec 64} (_h0F : f64IsFinite reg0 = true) :
    f64ValRat reg0 ≤
      f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) := by
  exact r_le_add_r (penCoord_l1_nonneg P β c)

private theorem primalCoordRho_lower_pos {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {rhoBit bjBit b2 rb2 halfRb2 reg1 reg2 : BitVec 64}
    (hbEq : f64ValRat bjBit = β c) (hrhoEq : f64ValRat rhoBit = P.rho c)
    (hb2 : f64IsFinite b2 = true → f64IsFinite bjBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat b2 ≤ f64ValRat bjBit * f64ValRat bjBit)
    (hrb2 : f64IsFinite rb2 = true → f64IsFinite rhoBit = true ∧ f64IsFinite b2 = true ∧
      f64ValRat rb2 ≤ f64ValRat rhoBit * f64ValRat b2)
    (hhalf : f64IsFinite halfRb2 = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite rb2 = true ∧
      f64ValRat halfRb2 ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat rb2)
    (hadd : f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧ f64IsFinite halfRb2 = true ∧
      f64ValRat reg2 ≤ f64ValRat reg1 + f64ValRat halfRb2)
    (h2F : f64IsFinite reg2 = true) :
    f64IsFinite reg1 = true ∧
    f64ValRat reg2 ≤ f64ValRat reg1 + (P.rho c / 2) * ratSq (β c) := by
  obtain ⟨h1F, hhrF, haddLe⟩ := hadd h2F
  obtain ⟨_, hrbF, hhalfLe⟩ := hhalf hhrF
  obtain ⟨_, hb2F, hrbLe⟩ := hrb2 hrbF
  obtain ⟨_, _, hb2Le⟩ := hb2 hb2F
  rw [f64ValRat_half] at hhalfLe
  rw [hrhoEq] at hrbLe
  rw [hbEq] at hb2Le
  have h1 := Rat.mul_le_mul_of_nonneg_left hb2Le (P.hrho c)
  have hhalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left (r_tr hrbLe h1) hhalfNN
  refine ⟨h1F, ?_⟩
  unfold ratSq
  have hmul : (1 / 2 : Rat) * (P.rho c * (β c * β c)) = (P.rho c / 2) * (β c * β c) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (1 / 2) (P.rho c), Rat.div_def, Rat.div_def, Rat.one_mul]
  exact r_tr haddLe (Rat.add_le_add_left.mpr (hmul ▸ r_tr hhalfLe h2))

private theorem primalCoordRho_lower_skip {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {reg1 : BitVec 64} (h1F : f64IsFinite reg1 = true) :
    f64IsFinite reg1 = true ∧
    f64ValRat reg1 ≤ f64ValRat reg1 + (P.rho c / 2) * ratSq (β c) := by
  exact ⟨h1F, r_le_add_r (penCoord_rho_nonneg P β c)⟩

private theorem primalL1_lower_acc_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {bjBit l1Old l1New : BitVec 64}
    (hbjV : f64ValRat bjBit = β ⟨j, hj⟩)
    (hPrev : f64ValRat l1Old ≤ rangeSum g0 j (fun c => (β c).abs))
    (hadd : f64IsFinite l1New = true →
      f64IsFinite l1Old = true ∧ f64IsFinite (bjBit &&& 0x7FFFFFFFFFFFFFFF#64) = true ∧
      f64ValRat l1New ≤ f64ValRat l1Old + f64ValRat (bjBit &&& 0x7FFFFFFFFFFFFFFF#64))
    (hNewF : f64IsFinite l1New = true) (hNewPos : 0 < f64ValRat l1New) :
    f64IsFinite l1New = true ∧ 0 ≤ f64ValRat l1New ∧
    f64ValRat l1New ≤ rangeSum g0 (j + 1) (fun c => (β c).abs) := by
  obtain ⟨_, _, haddLe⟩ := hadd hNewF
  rw [f64ValRat_fabs, hbjV] at haddLe
  rw [rangeSum_step hg0 hj]
  exact ⟨hNewF, Rat.le_of_lt hNewPos, r_tr haddLe (Rat.add_le_add_right.mpr hPrev)⟩

private theorem primalL1_lower_skip_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {l1Old : BitVec 64}
    (hPrev : f64IsFinite l1Old = true ∧ 0 ≤ f64ValRat l1Old ∧
      f64ValRat l1Old ≤ rangeSum g0 j (fun c => (β c).abs)) :
    f64IsFinite l1Old = true ∧ 0 ≤ f64ValRat l1Old ∧
    f64ValRat l1Old ≤ rangeSum g0 (j + 1) (fun c => (β c).abs) := by
  rw [rangeSum_step hg0 hj]
  exact ⟨hPrev.1, hPrev.2.1, r_tr hPrev.2.2 (r_le_add_r (rat_abs_nonneg (β ⟨j, hj⟩)))⟩

private theorem primalL2_lower_acc_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {bjBit l2Old b2 l2New : BitVec 64}
    (hbjV : f64ValRat bjBit = β ⟨j, hj⟩)
    (hPrev : f64ValRat l2Old ≤ rangeSum g0 j (fun c => ratSq (β c)))
    (hb2 : f64IsFinite b2 = true → f64IsFinite bjBit = true ∧ f64IsFinite bjBit = true ∧
      f64ValRat b2 ≤ f64ValRat bjBit * f64ValRat bjBit)
    (hadd : f64IsFinite l2New = true → f64IsFinite l2Old = true ∧ f64IsFinite b2 = true ∧
      f64ValRat l2New ≤ f64ValRat l2Old + f64ValRat b2)
    (hNewF : f64IsFinite l2New = true) (hNewPos : 0 < f64ValRat l2New) :
    f64IsFinite l2New = true ∧ 0 ≤ f64ValRat l2New ∧
    f64ValRat l2New ≤ rangeSum g0 (j + 1) (fun c => ratSq (β c)) := by
  obtain ⟨_, hb2F, haddLe⟩ := hadd hNewF
  obtain ⟨_, _, hb2Le⟩ := hb2 hb2F
  rw [hbjV] at hb2Le
  have hb2Le' : f64ValRat b2 ≤ ratSq (β ⟨j, hj⟩) := hb2Le
  rw [rangeSum_step hg0 hj]
  exact ⟨hNewF, Rat.le_of_lt hNewPos, r_tr haddLe (r_add_le hPrev hb2Le')⟩

private theorem primalL2_lower_skip_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {l2Old : BitVec 64}
    (hPrev : f64IsFinite l2Old = true ∧ 0 ≤ f64ValRat l2Old ∧
      f64ValRat l2Old ≤ rangeSum g0 j (fun c => ratSq (β c))) :
    f64IsFinite l2Old = true ∧ 0 ≤ f64ValRat l2Old ∧
    f64ValRat l2Old ≤ rangeSum g0 (j + 1) (fun c => ratSq (β c)) := by
  rw [rangeSum_step hg0 hj]
  exact ⟨hPrev.1, hPrev.2.1, r_tr hPrev.2.2 (r_le_add_r (ratSq_nonneg (β ⟨j, hj⟩)))⟩

private theorem primalLoop5a_lower_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {regStart regC reg1 reg2 : BitVec 64}
    (hregC : f64ValRat regC ≤ f64ValRat regStart + rangeSum g0 j (fun c => P.penCoord c (β c)))
    (hreg1 : f64IsFinite reg1 = true →
      f64ValRat reg1 ≤ f64ValRat regC + (P.lamPos ⟨j, hj⟩ * ratPosPart (β ⟨j, hj⟩) +
        P.lamNeg ⟨j, hj⟩ * ratNegPart (β ⟨j, hj⟩)))
    (hreg2 : f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧
      f64ValRat reg2 ≤ f64ValRat reg1 + (P.rho ⟨j, hj⟩ / 2) * ratSq (β ⟨j, hj⟩))
    (h2F : f64IsFinite reg2 = true) :
    f64ValRat reg2 ≤ f64ValRat regStart + rangeSum g0 (j + 1) (fun c => P.penCoord c (β c)) := by
  obtain ⟨h1F, hle2⟩ := hreg2 h2F
  have hle1 := hreg1 h1F
  rw [rangeSum_step hg0 hj]
  have hpen : P.penCoord ⟨j, hj⟩ (β ⟨j, hj⟩) =
      P.lamPos ⟨j, hj⟩ * ratPosPart (β ⟨j, hj⟩) + P.lamNeg ⟨j, hj⟩ * ratNegPart (β ⟨j, hj⟩) +
      (P.rho ⟨j, hj⟩ / 2) * ratSq (β ⟨j, hj⟩) := rfl
  rw [hpen, ← Rat.add_assoc, ← Rat.add_assoc]
  exact r_tr hle2 (Rat.add_le_add_right.mpr (r_tr hle1 (Rat.add_le_add_right.mpr hregC)))

private theorem primalGroupBlock_lower_elitist {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {gwBit l1Lo l1Sq gwL1Sq halfGw regStart regMid regAfter : BitVec 64}
    (hkind : P.gKind gF = .elitist) (hgwEq : f64ValRat gwBit = P.gWeight gF)
    (hBase : f64ValRat regMid ≤
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)))
    (hl1NN : 0 ≤ f64ValRat l1Lo)
    (hl1Le : f64ValRat l1Lo ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs))
    (hl1Sq : f64IsFinite l1Sq = true → f64IsFinite l1Lo = true ∧ f64IsFinite l1Lo = true ∧
      f64ValRat l1Sq ≤ f64ValRat l1Lo * f64ValRat l1Lo)
    (hgwSq : f64IsFinite gwL1Sq = true → f64IsFinite gwBit = true ∧ f64IsFinite l1Sq = true ∧
      f64ValRat gwL1Sq ≤ f64ValRat gwBit * f64ValRat l1Sq)
    (hhalf : f64IsFinite halfGw = true →
      f64IsFinite 0x3FE0000000000000#64 = true ∧ f64IsFinite gwL1Sq = true ∧
      f64ValRat halfGw ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat gwL1Sq)
    (hadd : f64IsFinite regAfter = true → f64IsFinite regMid = true ∧ f64IsFinite halfGw = true ∧
      f64ValRat regAfter ≤ f64ValRat regMid + f64ValRat halfGw)
    (hAfterF : f64IsFinite regAfter = true) :
    ∀ s_g : Rat, 0 ≤ s_g →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g →
      f64ValRat regAfter ≤ f64ValRat regStart + P.blockPen gF β s_g := by
  intro s_g _ _
  obtain ⟨_, hHalfF, haddLe⟩ := hadd hAfterF
  obtain ⟨_, hGwSqF, hhalfLe⟩ := hhalf hHalfF
  obtain ⟨_, hL1SqF, hgwLe⟩ := hgwSq hGwSqF
  obtain ⟨_, _, hl1SqLe⟩ := hl1Sq hL1SqF
  have hS1nn : 0 ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) :=
    rangeSum_nonneg fun c _ _ => rat_abs_nonneg (β c)
  have hSqLe : f64ValRat l1Sq ≤ ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hl1Le hl1NN
    have h2 := Rat.mul_le_mul_of_nonneg_right hl1Le hS1nn
    unfold ratSq; exact r_tr hl1SqLe (r_tr h1 h2)
  rw [hgwEq] at hgwLe; rw [f64ValRat_half] at hhalfLe
  have h1 := Rat.mul_le_mul_of_nonneg_left hSqLe (P.hgWeight gF)
  have hhalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left (r_tr hgwLe h1) hhalfNN
  unfold UnifiedProb.blockPen; rw [hkind]
  have hmul : (1 / 2 : Rat) * (P.gWeight gF * ratSq (rangeSum (P.g0 gF) (P.g1 gF)
      (fun c => (β c).abs))) = (P.gWeight gF / 2) * ratSq (rangeSum (P.g0 gF) (P.g1 gF)
      (fun c => (β c).abs)) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (1 / 2) (P.gWeight gF), Rat.div_def, Rat.div_def, Rat.one_mul]
  rw [← Rat.add_assoc]
  exact r_tr haddLe (r_add_le hBase (hmul ▸ r_tr hhalfLe h2))

private theorem primalGroupBlock_lower_sgl {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {gwBit l2sqLo sqBit gwSq regStart regMid regAfter : BitVec 64}
    (hkind : P.gKind gF = .groupSgl) (hgwEq : f64ValRat gwBit = P.gWeight gF)
    (hBase : f64ValRat regMid ≤
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)))
    (hl2Le : f64ValRat l2sqLo ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)))
    (hsq : f64IsFinite sqBit = true → f64IsFinite l2sqLo = true ∧ 0 ≤ f64ValRat l2sqLo ∧
      0 ≤ f64ValRat sqBit ∧ ratSq (f64ValRat sqBit) ≤ f64ValRat l2sqLo)
    (hgw : f64IsFinite gwSq = true → f64IsFinite gwBit = true ∧ f64IsFinite sqBit = true ∧
      f64ValRat gwSq ≤ f64ValRat gwBit * f64ValRat sqBit)
    (hadd : f64IsFinite regAfter = true → f64IsFinite regMid = true ∧ f64IsFinite gwSq = true ∧
      f64ValRat regAfter ≤ f64ValRat regMid + f64ValRat gwSq)
    (hAfterF : f64IsFinite regAfter = true) :
    ∀ s_g : Rat, 0 ≤ s_g →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g →
      f64ValRat regAfter ≤ f64ValRat regStart + P.blockPen gF β s_g := by
  intro s_g hs0 hsSq
  obtain ⟨_, hGwF, haddLe⟩ := hadd hAfterF
  obtain ⟨_, hSqF, hgwLe⟩ := hgw hGwF
  obtain ⟨_, _, hSqNN, hSqLe⟩ := hsq hSqF
  have hsnLe : f64ValRat sqBit ≤ s_g :=
    rat_le_of_ratSq_le_of_nonneg hSqNN hs0 (r_tr hSqLe (r_tr hl2Le hsSq))
  rw [hgwEq] at hgwLe
  have h1 := Rat.mul_le_mul_of_nonneg_left hsnLe (P.hgWeight gF)
  unfold UnifiedProb.blockPen; rw [hkind, ← Rat.add_assoc]
  exact r_tr haddLe (r_add_le hBase (r_tr hgwLe h1))

private theorem primalGroupBlock_lower_skip {P : UnifiedProb} {β : RVec P.p} (gF : Fin P.effNg)
    {regStart regMid : BitVec 64}
    (hBase : f64ValRat regMid ≤
      f64ValRat regStart + rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)))
    (_hMidF : f64IsFinite regMid = true) :
    ∀ s_g : Rat, 0 ≤ s_g →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g →
      f64ValRat regMid ≤ f64ValRat regStart + P.blockPen gF β s_g := by
  intro s_g hs0 _
  unfold UnifiedProb.blockPen
  cases P.gKind gF with
  | bwen => exact hBase
  | elitist =>
    have h1 := Rat.mul_nonneg (rat_div_nonneg (P.hgWeight gF) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)))
    rw [← Rat.add_assoc]; exact r_tr hBase (r_le_add_r h1)
  | groupSgl =>
    have h1 := Rat.mul_nonneg (P.hgWeight gF) hs0
    rw [← Rat.add_assoc]; exact r_tr hBase (r_le_add_r h1)

private theorem primalLoop5_lower_step {P : UnifiedProb} {β : RVec P.p} {g : Nat}
    (hg : g < P.effNg) {reg_lo regAfter : BitVec 64}
    (hregInv : ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ →
      f64ValRat reg_lo ≤
        finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sβ k) else 0))
    (hBlk : ∀ s_g : Rat, 0 ≤ s_g →
      rangeSum (P.g0 ⟨g, hg⟩) (P.g1 ⟨g, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g →
      f64ValRat regAfter ≤ f64ValRat reg_lo + P.blockPen ⟨g, hg⟩ β s_g) :
    ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ →
      f64ValRat regAfter ≤
        finSum (fun k : Fin P.effNg => if k.val < g + 1 then P.blockPen k β (sβ k) else 0) := by
  intro sβ hsβ
  have hPrev := hregInv sβ hsβ
  have hCur := hBlk (sβ ⟨g, hg⟩) (hsβ ⟨g, hg⟩).1 (hsβ ⟨g, hg⟩).2
  rw [finSum_prefix_step g hg (fun k => P.blockPen k β (sβ k))]
  exact r_tr hCur (Rat.add_le_add_right.mpr hPrev)

private theorem primalFinal_lower_obj {P : UnifiedProb} {β : RVec P.p}
    {fit_lo reg_lo pLo : BitVec 64}
    (hFitBd : f64ValRat fit_lo ≤ (1 / 2) * normSq (P.res β))
    (hregInv : ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ →
      f64ValRat reg_lo ≤
        finSum (fun k : Fin P.effNg => if k.val < P.effNg then P.blockPen k β (sβ k) else 0))
    (hpLo : f64IsFinite pLo = true → f64IsFinite fit_lo = true ∧ f64IsFinite reg_lo = true ∧
      f64ValRat pLo ≤ f64ValRat fit_lo + f64ValRat reg_lo)
    (hpLoF : f64IsFinite pLo = true) :
    ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ → f64ValRat pLo ≤ P.unifiedObj β sβ := by
  intro sβ hsβ
  obtain ⟨_, _, haddLe⟩ := hpLo hpLoF
  have hRegLe := hregInv sβ hsβ
  have hFull : finSum (fun k : Fin P.effNg =>
      if k.val < P.effNg then P.blockPen k β (sβ k) else 0) =
      finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) :=
    finSum_congr fun k => by simp [k.isLt]
  rw [hFull] at hRegLe
  unfold UnifiedProb.unifiedObj
  exact r_tr haddLe (r_add_le hFitBd hRegLe)

/-! ## 2. Structural Sub-AST Slices (`c0_subexpr_slice!`) & Sliced WP Phases -/

private c0_subexpr_slice! plHeadSlice from bwen_vsolv_primal_lower_body at [] cut
  [kRes at [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]]

private c0_subexpr_slice! plResSlice from bwen_vsolv_primal_lower_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF] cut
  [kFit at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr_slice! plFitSlice from bwen_vsolv_primal_lower_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF] cut
  [kReg at [to_group, body 0, to_group, body 0, to_jnz, jnzF]]

private c0_subexpr_slice! plRegSlice from bwen_vsolv_primal_lower_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_jnz, jnzF] cut
  [kGrpIn at [to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzT,
    to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]]

private c0_subexpr_slice! plGrpInnerSlice from bwen_vsolv_primal_lower_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0] cut
  [kGrpPen at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr_slice! plGrpPenSlice from bwen_vsolv_primal_lower_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_jnz, jnzF] cut []

private theorem pl_decomp (probPtr betaPtr work2nPtr : BitVec 64) :
    bwen_vsolv_primal_lower_body Val Cont (probPtr, betaPtr, work2nPtr, ()) =
      plHeadSlice probPtr betaPtr work2nPtr fun n p aPtr =>
        plResSlice probPtr betaPtr work2nPtr n p aPtr fun j3 nnz =>
          plFitSlice work2nPtr n aPtr nnz fun r2Lo =>
            plRegSlice probPtr j3 r2Lo fun Js5 regLo g g0 g1 kd gw =>
              plGrpInnerSlice probPtr betaPtr regLo g0 g1 kd gw fun j5a regC l1Lo l2sqLo =>
                plGrpPenSlice Js5 g kd gw j5a regC l1Lo l2sqLo :=
  rfl

private def PlMem (probPtr betaPtr work2nPtr aPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R

private theorem bv64_addr_x_idx (pX j n k : BitVec 64) :
    pX + j * n * 8#64 + k * 8#64 =
      pX + BitVec.ofNat 64 (8 * (j.toNat * n.toNat + k.toNat)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq,
    BitVec.mul_add, BitVec.mul_comm 8#64 (j * n), BitVec.mul_comm 8#64 k]

private theorem x_idx_lt {j k n p len : Nat} (hlen : len = n * p) (hj : j < p) (hk : k < n) :
    j * n + k < len := by
  rw [hlen, Nat.mul_comm n p]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (j * n))
    (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul j n).symm) (Nat.mul_le_mul_right n hj))

private theorem plMem_grp_pos {probPtr betaPtr work2nPtr aPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
      array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R) m := by
  unfold PlMem at hm; simp only [hne, ↓reduceIte] at hm; exact hm

private theorem sep_pl_0 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A0 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A0 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_1 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A1 ⋆ (A0 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A1 ⋆ (A0 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_2 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A2 ⋆ (A0 ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A2 ⋆ (A0 ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_3 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A3 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A3 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_4 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A4 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A4 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_5 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A5 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A5 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_6 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A6 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A6 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_7 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A7 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A7 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_9 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A9 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A9 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_10 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A10 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A10 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_10_back {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop}
    {m : Mem 64} (h : (A10 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A11 ⋆ R)) m) :
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m :=
  (by fperm : (A10 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A11 ⋆ R)) =
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) ▸ h

private theorem sep_pl_11 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (A11 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (A11 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ R))) ▸ h

private theorem sep_pl_11_back {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop}
    {m : Mem 64} (h : (A11 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ R)) m) :
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m :=
  (by fperm : (A11 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ R)) =
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) ▸ h

private theorem sep_pl_g0 {A0 A1 A2 A3 A4 A5 A6 A7 G0 G1 G2 A9 A10 A11 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ (G0 ⋆ G1 ⋆ G2) ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (G0 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ G1 ⋆ G2 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ (G0 ⋆ G1 ⋆ G2) ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (G0 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ G1 ⋆ G2 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_g1 {A0 A1 A2 A3 A4 A5 A6 A7 G0 G1 G2 A9 A10 A11 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ (G0 ⋆ G1 ⋆ G2) ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (G1 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ G0 ⋆ G2 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ (G0 ⋆ G1 ⋆ G2) ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (G1 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ G0 ⋆ G2 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_g2 {A0 A1 A2 A3 A4 A5 A6 A7 G0 G1 G2 A9 A10 A11 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ (G0 ⋆ G1 ⋆ G2) ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (G2 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ G0 ⋆ G1 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ (G0 ⋆ G1 ⋆ G2) ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    (G2 ⋆ (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ G0 ⋆ G1 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R))) ▸ h

private theorem sep_pl_of_prob {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : ((A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) ⋆ A9 ⋆ (A10 ⋆ A11) ⋆ R) m) :
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m :=
  (by fperm : ((A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) ⋆ A9 ⋆ (A10 ⋆ A11) ⋆ R) =
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) ▸ h

private theorem sep_prob_of_pl {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    ((A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) ⋆ A9 ⋆ (A10 ⋆ A11) ⋆ R) m :=
  (by fperm : (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) =
    ((A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) ⋆ A9 ⋆ (A10 ⋆ A11) ⋆ R)) ▸ h

private theorem wp_pl_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (sep_pl_0 hm), hk⟩

private theorem wp_pl_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = betaPtr + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx betaPtr j)) ▸ loadVal_array64 hj (sep_pl_9 hm), hk⟩

private theorem wp_pl_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = ps.pLo + j * 8#64) (hj : j.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.loWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLo j)) ▸ loadVal_array64 hj (sep_pl_6 hm), hk⟩

private theorem wp_pl_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = ps.pHi + j * 8#64) (hj : j.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.hiWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pHi j)) ▸ loadVal_array64 hj (sep_pl_7 hm), hk⟩

private theorem wp_pl_ld_y {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = ps.pY + i * 8#64) (hi : i.toNat < pb.yWs.length)
    (hk : wp Γ Q X (k (pb.yWs[i.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.yWs[i.toNat]'hi,
    (ha.trans (bv64_addr_idx ps.pY i)) ▸ loadVal_array64 hi (sep_pl_2 hm), hk⟩

private theorem wp_pl_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamPos j)) ▸ loadVal_array64 hj (sep_pl_3 hm), hk⟩

private theorem wp_pl_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamNeg j)) ▸ loadVal_array64 hj (sep_pl_4 hm), hk⟩

private theorem wp_pl_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = ps.pRho + j * 8#64) (hj : j.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.rhoWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pRho j)) ▸ loadVal_array64 hj (sep_pl_5 hm), hk⟩

private theorem wp_pl_ld_x {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (j kt : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = ps.pX + j * ps.n * 8#64 + kt * 8#64)
    (hidx : j.toNat * ps.n.toNat + kt.toNat < pb.xWs.length)
    (hk : wp Γ Q X (k (pb.xWs[j.toNat * ps.n.toNat + kt.toNat]'hidx)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨pb.xWs[j.toNat * ps.n.toNat + kt.toNat]'hidx,
    (ha.trans (bv64_addr_x_idx ps.pX j ps.n kt)) ▸ loadVal_array64 hidx (sep_pl_1 hm), hk⟩

private theorem wp_pl_ld_r {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = work2nPtr + i * 8#64) (hi : i.toNat < rWs.length)
    (hk : wp Γ Q X (k (rWs[i.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨rWs[i.toNat]'hi,
    (ha.trans (bv64_addr_idx work2nPtr i)) ▸ loadVal_array64 hi (sep_pl_10 hm), hk⟩

private theorem wp_pl_ld_a {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = aPtr + i * 8#64) (hi : i.toNat < aWs.length)
    (hk : wp Γ Q X (k (aWs[i.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨aWs[i.toNat]'hi,
    (ha.trans (bv64_addr_idx aPtr i)) ▸ loadVal_array64 hi (sep_pl_11 hm), hk⟩

private theorem wp_pl_st_r {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : BitVec 64) {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = work2nPtr + i * 8#64) (hi : i.toNat < rWs.length)
    (hk : ∀ m', PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs (rWs.set i.toNat v.val) aWs R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx work2nPtr i)
  let ⟨hok, hst⟩ := store_array64_f64 (a := work2nPtr) v.val hi (sep_pl_10 hm)
  ⟨haddr ▸ hok, hk _ (sep_pl_10_back (haddr ▸ hst))⟩

private theorem wp_pl_st_a {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : BitVec 64) {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (ha : a.val = aPtr + i * 8#64) (hi : i.toNat < aWs.length)
    (hk : ∀ m', PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs (aWs.set i.toNat v.val) R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx aPtr i)
  let ⟨hok, hst⟩ := store_array64_f64 (a := aPtr) v.val hi (sep_pl_11 hm)
  ⟨haddr ▸ hok, hk _ (sep_pl_11_back (haddr ▸ hst))⟩

private theorem wp_pl_ld_gPtr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (idx : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (hne : ps.nGroups ≠ 0#64) (ha : a.val = ps.pGroupPtr + idx * 4#64)
    (hi : idx.toNat < pb.gPtrWs.length)
    (hk : wp Γ Q X (k (pb.gPtrWs[idx.toNat]'hi)) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gPtrWs[idx.toNat]'hi,
    (ha.trans (bv64_addr_idx4 ps.pGroupPtr idx)) ▸
      loadVal_array (t := i32) (by decide) hi (sep_pl_g0 (plMem_grp_pos hm hne)), hk⟩

private theorem wp_pl_ld_gKind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (hne : ps.nGroups ≠ 0#64) (ha : a.val = ps.pGroupKind + g * 4#64)
    (hg : g.toNat < pb.gKindWs.length)
    (hk : wp Γ Q X (k (pb.gKindWs[g.toNat]'hg)) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gKindWs[g.toNat]'hg,
    (ha.trans (bv64_addr_idx4 ps.pGroupKind g)) ▸
      loadVal_array (t := i32) (by decide) hg (sep_pl_g1 (plMem_grp_pos hm hne)), hk⟩

private theorem wp_pl_ld_gW {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (g : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m)
    (hne : ps.nGroups ≠ 0#64) (ha : a.val = ps.pGroupW + g * 8#64)
    (hg : g.toNat < pb.gWws.length)
    (hk : wp Γ Q X (k (pb.gWws[g.toNat]'hg)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.gWws[g.toNat]'hg,
    (ha.trans (bv64_addr_idx ps.pGroupW g)) ▸
      loadVal_array64 hg (sep_pl_g2 (plMem_grp_pos hm hne)), hk⟩

private theorem lt_pow64_of_le_dim {n : Nat} (h : n ≤ bwenMaxDim) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem pl_grp_pen_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {reg_lo g gw j5a regC l1Lo l2sqLo : BitVec 64} {kd : BitVec 32}
    {P : UnifiedProb} {β : RVec P.p} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hSqrtLo : Γ.Has "f64_sqrt_lo" f64SqrtLoSpec)
    (hQ_ninf : Q (0xFFF0000000000000#64, ()) m3)
    (hgLt : g.toNat < P.effNg)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩))
    (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hgLt⟩)
    (hregC : f64ValRat regC ≤
      f64ValRat reg_lo + rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩)
        (fun c => P.penCoord c (β c)))
    (hl1C : f64IsFinite l1Lo = true ∧ 0 ≤ f64ValRat l1Lo ∧
      f64ValRat l1Lo ≤ rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩)
        (fun c => (β c).abs))
    (hl2C : f64IsFinite l2sqLo = true ∧ 0 ≤ f64ValRat l2sqLo ∧
      f64ValRat l2sqLo ≤ rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩)
        (fun c => ratSq (β c)))
    (hregInv : ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ →
      f64ValRat reg_lo ≤ finSum (fun k : Fin P.effNg =>
        if k.val < g.toNat then P.blockPen k β (sβ k) else 0))
    (ih5 : ∀ (xs : Tup Val [i64, f64, i64]),
      P.effNg - xs.2.2.1.toNat < P.effNg - g.toNat →
      (xs.2.2.1.toNat ≤ P.effNg ∧ f64IsFinite xs.2.1 = true ∧
        ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ →
          f64ValRat xs.2.1 ≤ finSum (fun k : Fin P.effNg =>
            if k.val < xs.2.2.1.toNat then P.blockPen k β (sβ k) else 0)) →
      J5 xs m3) :
    wp Γ Q X (plGrpPenSlice (J5, ()) g kd gw j5a regC l1Lo l2sqLo) m3 := by
  unfold plGrpPenSlice
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  have hEffLt64 : P.effNg < 2 ^ 64 := primal_effNg_lt64 P
  have ⟨hElIff, hSglIff, _⟩ := bwen_gkind_decode_cases hkdDec
  let P_blk (regAfter : BitVec 64) : Prop :=
    f64IsFinite regAfter = true →
      ∀ s_g : Rat, 0 ≤ s_g →
        rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g →
        f64ValRat regAfter ≤ f64ValRat reg_lo + P.blockPen gF β s_g
  have hBlkSkip : P_blk regC := primalGroupBlock_lower_skip gF hregC
  refine wp_join_same (ts := [f64]) (fun xs => P_blk xs.1)
    (fun _ (regAfter, ()) hBlk => ?_) (fun Jb hJb => ?_)
  · -- Check `iv_is_finite(regAfter)` and re-enter Loop 5
    fsteps_straight
    refine wp_jnz_split (fun hFinB => ?_) (fun _ => by fsteps_straight; exact hQ_ninf)
    fsteps_straight
    have hAF : f64IsFinite regAfter = true :=
      (f64IsFinite_iff_expMask regAfter).mpr (bne_iff_ne.mp hFinB)
    obtain ⟨hg1, hg1Le, hmeas⟩ := bv64_measure_sub1 hgLt hEffLt64
    exact ih5 _ hmeas ⟨hg1Le, hAF, hg1.symm ▸ primalLoop5_lower_step hgLt hregInv (hBlk hAF)⟩
  · refine wp_join0_same True (fun _ _ => ?_) (fun Je hJe => ?_)
    · -- `else if (kd == 2 && gw > 0 && l2sq_lo > 0)`
      fsteps_straight
      refine wp_join_same (ts := [f64]) (fun xs => P_blk xs.1)
        (fun _ (x, ()) hx => by fsteps_straight; exact hJb (x, ()) hx) (fun Jb' hJb' => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hkd2B => ?_)
        (fun _ => by fsteps_straight; exact hJb' (regC, ()) hBlkSkip)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJb' (regC, ()) hBlkSkip)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJb' (regC, ()) hBlkSkip)
      fsteps_straight
      refine head_wp_call rfl (hSqrtLo _ _ _ X fun sqBit hsqBit => ?_)
      fsteps_straight
      refine wp_join_same (ts := [f64]) (fun xs => P_blk xs.1)
        (fun _ (x, ()) hx => by fsteps_straight; exact hJb' (x, ()) hx) (fun _ hJt1 => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt1 (regC, ()) hBlkSkip)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt1 (regC, ()) hBlkSkip)
      fsteps_straight
      refine head_wp_call rfl (hMulLo _ _ _ X fun gwSq hgwSq => ?_)
      fsteps_straight
      refine wp_join_same (ts := [f64]) (fun xs => P_blk xs.1)
        (fun _ (x, ()) hx => by fsteps_straight; exact hJt1 (x, ()) hx) (fun _ hJt2 => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt2 (regC, ()) hBlkSkip)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt2 (regC, ()) hBlkSkip)
      fsteps_straight
      refine head_wp_call rfl (hAddLo _ _ _ X fun regAfter haddA => ?_)
      fsteps_straight
      exact hJt2 (regAfter, ())
        (primalGroupBlock_lower_sgl gF (hSglIff.mp (beq_iff_eq.mp hkd2B)) hgwV hregC
          hl2C.2.2 hsqBit hgwSq haddA)
    · -- `if (kd == 1 && gw > 0 && l1_lo > 0)`
      fsteps_straight
      refine wp_jnz_split (fun hkd1B => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
      fsteps_straight
      refine head_wp_call rfl (hMulLo _ _ _ X fun l1Sq hl1Sq => ?_)
      fsteps_straight
      refine wp_join_same (ts := [f64]) (fun xs => P_blk xs.1)
        (fun _ (x, ()) hx => by fsteps_straight; exact hJb (x, ()) hx) (fun _ hJt1 => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt1 (regC, ()) hBlkSkip)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt1 (regC, ()) hBlkSkip)
      fsteps_straight
      refine head_wp_call rfl (hMulLo _ _ _ X fun gwL1Sq hgwL1Sq => ?_)
      fsteps_straight
      refine wp_join_same (ts := [f64]) (fun xs => P_blk xs.1)
        (fun _ (x, ()) hx => by fsteps_straight; exact hJt1 (x, ()) hx) (fun _ hJt2 => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt2 (regC, ()) hBlkSkip)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt2 (regC, ()) hBlkSkip)
      fsteps_straight
      refine head_wp_call rfl (hMulLo _ _ _ X fun halfGw hhalfGw => ?_)
      fsteps_straight
      refine wp_join_same (ts := [f64]) (fun xs => P_blk xs.1)
        (fun _ (x, ()) hx => by fsteps_straight; exact hJt2 (x, ()) hx) (fun _ hJt3 => ?_)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt3 (regC, ()) hBlkSkip)
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hJt3 (regC, ()) hBlkSkip)
      fsteps_straight
      refine head_wp_call rfl (hAddLo _ _ _ X fun regAfter haddA => ?_)
      fsteps_straight
      exact hJt3 (regAfter, ())
        (primalGroupBlock_lower_elitist gF (hElIff.mp (beq_iff_eq.mp hkd1B)) hgwV
          hregC hl1C.2.1 hl1C.2.2 hl1Sq hgwL1Sq hhalfGw haddA)

private theorem pl_grp_inner_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr reg_lo g g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {J5 : Cont [i64, f64, i64]}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hSqrtLo : Γ.Has "f64_sqrt_lo" f64SqrtLoSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hm4 : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs3 aWs3 R m3)
    (hQ_ninf : Q (0xFFF0000000000000#64, ()) m3)
    (hgLt : g.toNat < P.effNg)
    (hg0Eq : g0.toNat = P.g0 ⟨g.toNat, hgLt⟩)
    (hg1Eq : g1.toNat = P.g1 ⟨g.toNat, hgLt⟩)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩))
    (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hgLt⟩)
    (hregLoF : f64IsFinite reg_lo = true)
    (hregInv : ∀ sβ : Fin P.effNg → Rat,
      P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ →
      f64ValRat reg_lo ≤ finSum (fun k : Fin P.effNg =>
        if k.val < g.toNat then
          P.blockPen k (fun j => f64ValRat (betaWs.getD j.val 0#64)) (sβ k)
        else 0))
    (ih5 : ∀ (xs : Tup Val [i64, f64, i64]),
      P.effNg - xs.2.2.1.toNat < P.effNg - g.toNat →
      (xs.2.2.1.toNat ≤ P.effNg ∧ f64IsFinite xs.2.1 = true ∧
        ∀ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ →
          f64ValRat xs.2.1 ≤ finSum (fun k : Fin P.effNg =>
            if k.val < xs.2.2.1.toNat then
              P.blockPen k (fun j => f64ValRat (betaWs.getD j.val 0#64)) (sβ k)
            else 0)) →
      J5 xs m3) :
    wp Γ Q X (plGrpInnerSlice probPtr betaPtr reg_lo g0 g1 kd gw
      fun j5a regC l1Lo l2sqLo => plGrpPenSlice (J5, ()) g kd gw j5a regC l1Lo l2sqLo) m3 := by
  unfold plGrpInnerSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  rcases hVal with ⟨_, _, _, _, _, _, _, _, _, _, _,
    _, _, hlpL, hlnL, hrhoL, _, _, _, _, _, hC, _, _⟩
  have hPpLt64 : P.p < 2 ^ 64 := lt_pow64_of_le_dim P.hp.2
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (j5a, regC, l1Lo, l2sqLo, ()) =>
      P.g0 gF ≤ j5a.toNat ∧ j5a.toNat ≤ P.g1 gF ∧
      f64IsFinite regC = true ∧
      f64ValRat regC ≤
        f64ValRat reg_lo + rangeSum (P.g0 gF) j5a.toNat (fun c => P.penCoord c (β c)) ∧
      (f64IsFinite l1Lo = true ∧ 0 ≤ f64ValRat l1Lo ∧
        f64ValRat l1Lo ≤ rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs)) ∧
      (f64IsFinite l2sqLo = true ∧ 0 ≤ f64ValRat l2sqLo ∧
        f64ValRat l2sqLo ≤ rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c))))
    (fun (j5a, _, _, _, ()) => P.g1 gF - j5a.toNat)
    (fun J5a hJ5a => ?_) (fun J5a (j5a, regC, l1Lo, l2sqLo, ()) hinv5a ih5a => ?_)
  · fsteps_straight
    refine hJ5a (g0, reg_lo, 0#64, 0#64, ()) ⟨hg0Eq ▸ Nat.le_refl _,
      hg0Eq ▸ Nat.le_of_lt hg01, hregLoF,
      by rw [hg0Eq, rangeSum_empty, Rat.add_zero]; exact Rat.le_refl, ?_, ?_⟩
    · exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero]; exact Rat.le_refl,
        by rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl⟩
    · exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero]; exact Rat.le_refl,
        by rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl⟩
  · rcases hinv5a with ⟨hj5aGe, hj5aLe, hregCF, hregC, hl1C, hl2C⟩
    fsteps_straight
    refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
    · -- Loop 5a body (`j5a < g1`)
      have hj5aLt : j5a.toNat < P.g1 gF := hg1Eq ▸ (decide_eq_true_iff.mp hLtB)
      have hj5aP : j5a.toNat < P.p := Nat.lt_of_lt_of_le hj5aLt hg1p
      let cF : Fin P.p := ⟨j5a.toNat, hj5aP⟩
      have hjb : j5a.toNat < betaWs.length := hbetaL.symm ▸ hj5aP
      have hjlp : j5a.toNat < pb.lpWs.length := hlpL.symm ▸ hj5aP
      have hjln : j5a.toNat < pb.lnWs.length := hlnL.symm ▸ hj5aP
      have hjrho : j5a.toNat < pb.rhoWs.length := hrhoL.symm ▸ hj5aP
      have hgb : betaWs[j5a.toNat]'hjb = betaWs.getD j5a.toNat 0#64 :=
        getElem_eq_getD betaWs 0#64 hjb rfl
      have hbjF : f64IsFinite (betaWs[j5a.toNat]'hjb) = true := hgb ▸ hBetaFin cF
      have hbjV : f64ValRat (betaWs[j5a.toNat]'hjb) = β cF := by rw [hgb]
      have hC_j := hC cF
      let P_reg1 (reg1 : BitVec 64) : Prop :=
        f64IsFinite reg1 = true →
          f64ValRat reg1 ≤ f64ValRat regC +
            (P.lamPos cF * ratPosPart (β cF) + P.lamNeg cF * ratNegPart (β cF))
      have hReg1Skip : P_reg1 regC := primalCoordL1_lower_skip cF
      fsteps_straight
      refine wp_pl_ld_beta j5a hm4 rfl hjb ?_
      fsteps_straight
      -- Join A: `lam_pos` / `lam_neg`
      refine wp_join_same (ts := [f64]) (fun xs => P_reg1 xs.1)
        (fun _ (reg1, ()) hreg1 => ?_) (fun Jr1 hJr1 => ?_)
      · -- Join B: `rho[j] > 0.0 && bj != 0.0`
        let P_reg2 (reg2 : BitVec 64) : Prop :=
          f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧
            f64ValRat reg2 ≤ f64ValRat reg1 + (P.rho cF / 2) * ratSq (β cF)
        have hReg2Skip : P_reg2 reg1 := primalCoordRho_lower_skip cF
        fsteps_straight
        refine wp_join_same (ts := [f64]) (fun xs => P_reg2 xs.1)
          (fun _ (reg2, ()) hreg2 => ?_) (fun Jr2 hJr2 => ?_)
        · -- Join C: `l1_lo` / `l2sq_lo`
          let P_l1 (l1' : BitVec 64) : Prop :=
            f64IsFinite l1' = true ∧ 0 ≤ f64ValRat l1' ∧
            f64ValRat l1' ≤ rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs)
          let P_l2 (l2' : BitVec 64) : Prop :=
            f64IsFinite l2' = true ∧ 0 ≤ f64ValRat l2' ∧
            f64ValRat l2' ≤ rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c))
          have hl1Skip : P_l1 l1Lo := primalL1_lower_skip_step hj5aGe hj5aP hl1C
          have hl2Skip : P_l2 l2sqLo := primalL2_lower_skip_step hj5aGe hj5aP hl2C
          fsteps_straight
          refine wp_join_same (ts := [f64, f64]) (fun xs => P_l1 xs.1 ∧ P_l2 xs.2.1)
            (fun _ (l1', l2sq', ()) ⟨hl1', hl2'⟩ => ?_) (fun Jc hJc => ?_)
          · -- Check `iv_is_finite(reg2)` and re-enter Loop 5a
            fsteps_straight
            refine wp_jnz_split (fun hFinB => ?_) (fun _ => by fsteps_straight; exact hQ_ninf)
            fsteps_straight
            have h2F : f64IsFinite reg2 = true :=
              (f64IsFinite_iff_expMask reg2).mpr (bne_iff_ne.mp hFinB)
            obtain ⟨h1, h1Le, hmeas⟩ := bv64_measure_sub1 hj5aLt (Nat.lt_of_le_of_lt hg1p hPpLt64)
            exact ih5a _ hmeas ⟨h1.symm ▸ Nat.le_succ_of_le hj5aGe, h1Le, h2F,
              h1.symm ▸ primalLoop5a_lower_step hj5aGe hj5aP hregC hreg1 hreg2 h2F,
              h1.symm ▸ hl1', h1.symm ▸ hl2'⟩
          · refine wp_join0_same True (fun _ _ => ?_) (fun Je2 hJe2 => ?_)
            · -- `else if (kd == 2 && gw > 0)`
              fsteps_straight
              refine wp_join_same (ts := [f64]) (fun xs => P_l2 xs.1)
                (fun _ (x, ()) hx => by fsteps_straight; exact hJc (l1Lo, x, ()) ⟨hl1Skip, hx⟩)
                (fun Jc' hJc' => ?_)
              fsteps_straight
              refine wp_jnz_split (fun _ => ?_)
                (fun _ => by fsteps_straight; exact hJc' (l2sqLo, ()) hl2Skip)
              fsteps_straight
              refine wp_jnz_split (fun _ => ?_)
                (fun _ => by fsteps_straight; exact hJc' (l2sqLo, ()) hl2Skip)
              fsteps_straight
              refine head_wp_call rfl (hMulLo _ _ _ X fun b2 hb2 => ?_)
              fsteps_straight
              refine wp_join_same (ts := [f64]) (fun xs => P_l2 xs.1)
                (fun _ (x, ()) hx => by fsteps_straight; exact hJc' (x, ()) hx) (fun _ hJt1 => ?_)
              fsteps_straight
              refine wp_jnz_split (fun _ => ?_)
                (fun _ => by fsteps_straight; exact hJt1 (l2sqLo, ()) hl2Skip)
              fsteps_straight
              refine wp_jnz_split (fun _ => ?_)
                (fun _ => by fsteps_straight; exact hJt1 (l2sqLo, ()) hl2Skip)
              fsteps_straight
              refine head_wp_call rfl (hAddLo _ _ _ X fun nl2 hnl2 => ?_)
              fsteps_straight
              refine wp_join_same (ts := [f64]) (fun xs => P_l2 xs.1)
                (fun _ (x, ()) hx => by fsteps_straight; exact hJt1 (x, ()) hx) (fun _ hJt2 => ?_)
              fsteps_straight
              refine wp_jnz_split (fun hFinB => ?_)
                (fun _ => by fsteps_straight; exact hJt2 (l2sqLo, ()) hl2Skip)
              fsteps_straight
              refine wp_jnz_split (fun hGtB => ?_)
                (fun _ => by fsteps_straight; exact hJt2 (l2sqLo, ()) hl2Skip)
              fsteps_straight
              have hnl2F : f64IsFinite nl2 = true :=
                (f64IsFinite_iff_expMask nl2).mpr (bne_iff_ne.mp hFinB)
              have hnl2Pos : 0 < f64ValRat nl2 := (fcmpLeaf_gt_zero_iff hnl2F).mp hGtB
              exact hJt2 (nl2, ())
                (primalL2_lower_acc_step hj5aGe hj5aP hbjV hl2C.2.2 hb2 hnl2 hnl2F hnl2Pos)
            · -- `if (kd == 1 && gw > 0)`
              fsteps_straight
              refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe2 trivial)
              fsteps_straight
              refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe2 trivial)
              fsteps_straight
              refine head_wp_call rfl (hAddLo _ _ _ X fun nl1 hnl1 => ?_)
              fsteps_straight
              refine wp_join_same (ts := [f64]) (fun xs => P_l1 xs.1)
                (fun _ (x, ()) hx => by fsteps_straight; exact hJc (x, l2sqLo, ()) ⟨hx, hl2Skip⟩)
                (fun _ hJt => ?_)
              fsteps_straight
              refine wp_jnz_split (fun hFinB => ?_)
                (fun _ => by fsteps_straight; exact hJt (l1Lo, ()) hl1Skip)
              fsteps_straight
              refine wp_jnz_split (fun hGtB => ?_)
                (fun _ => by fsteps_straight; exact hJt (l1Lo, ()) hl1Skip)
              fsteps_straight
              have hnl1F : f64IsFinite nl1 = true :=
                (f64IsFinite_iff_expMask nl1).mpr (bne_iff_ne.mp hFinB)
              have hnl1Pos : 0 < f64ValRat nl1 := (fcmpLeaf_gt_zero_iff hnl1F).mp hGtB
              exact hJt (nl1, ())
                (primalL1_lower_acc_step hj5aGe hj5aP hbjV hl1C.2.2 hnl1 hnl1F hnl1Pos)
        · -- Join B entry: `rho[j] > 0.0 && bj != 0.0`
          fsteps_straight
          refine wp_pl_ld_prob 7 ps.pRho hm4 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pl_ld_rho j5a hm4 rfl hjrho ?_
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJr2 (reg1, ()) hReg2Skip)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJr2 (reg1, ()) hReg2Skip)
          fsteps_straight
          refine head_wp_call rfl (hMulLo _ _ _ X fun b2 hb2 => ?_)
          fsteps_straight
          refine wp_join_same (ts := [f64]) (fun xs => P_reg2 xs.1)
            (fun _ (x, ()) hx => by fsteps_straight; exact hJr2 (x, ()) hx) (fun _ hJt1 => ?_)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt1 (reg1, ()) hReg2Skip)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt1 (reg1, ()) hReg2Skip)
          fsteps_straight
          refine wp_pl_ld_prob 7 ps.pRho hm4 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pl_ld_rho j5a hm4 rfl hjrho ?_
          fsteps_straight
          refine head_wp_call rfl (hMulLo _ _ _ X fun rb2 hrb2 => ?_)
          fsteps_straight
          refine wp_join_same (ts := [f64]) (fun xs => P_reg2 xs.1)
            (fun _ (x, ()) hx => by fsteps_straight; exact hJt1 (x, ()) hx) (fun _ hJt2 => ?_)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt2 (reg1, ()) hReg2Skip)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt2 (reg1, ()) hReg2Skip)
          fsteps_straight
          refine head_wp_call rfl (hMulLo _ _ _ X fun halfRb2 hhalfRb2 => ?_)
          fsteps_straight
          refine wp_join_same (ts := [f64]) (fun xs => P_reg2 xs.1)
            (fun _ (x, ()) hx => by fsteps_straight; exact hJt2 (x, ()) hx) (fun _ hJt3 => ?_)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt3 (reg1, ()) hReg2Skip)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt3 (reg1, ()) hReg2Skip)
          fsteps_straight
          refine head_wp_call rfl (hAddLo _ _ _ X fun reg2 hadd2 => ?_)
          fsteps_straight
          have hrhoV : f64ValRat (pb.rhoWs[j5a.toNat]'hjrho) = P.rho cF := by
            rw [getElem_eq_getD pb.rhoWs 0#64 hjrho rfl]; exact hC_j.2.2.2.2.2.1
          exact hJt3 (reg2, ()) (primalCoordRho_lower_pos cF hbjV hrhoV hb2 hrb2 hhalfRb2 hadd2)
      · -- Join A entry: `if (bj > 0 && lp > 0) ... else if (bj < 0 && ln > 0) ...`
        refine wp_join0_same True (fun _ _ => ?_) (fun Je1 hJe1 => ?_)
        · -- `else if (bj < 0 && ln > 0)`
          fsteps_straight
          refine wp_join_same (ts := [f64]) (fun xs => P_reg1 xs.1)
            (fun _ (x, ()) hx => by fsteps_straight; exact hJr1 (x, ()) hx) (fun Jr1' hJr1' => ?_)
          fsteps_straight
          refine wp_jnz_split (fun hbLtB => ?_)
            (fun _ => by fsteps_straight; exact hJr1' (regC, ()) hReg1Skip)
          fsteps_straight
          refine wp_pl_ld_prob 6 ps.pLamNeg hm4 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pl_ld_ln j5a hm4 rfl hjln ?_
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJr1' (regC, ()) hReg1Skip)
          fsteps_straight
          refine wp_pl_ld_prob 6 ps.pLamNeg hm4 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pl_ld_ln j5a hm4 rfl hjln ?_
          fsteps_straight
          refine head_wp_call rfl (hMulLo _ _ _ X fun prod hprod => ?_)
          fsteps_straight
          refine wp_join_same (ts := [f64]) (fun xs => P_reg1 xs.1)
            (fun _ (x, ()) hx => by fsteps_straight; exact hJr1' (x, ()) hx) (fun _ hJt => ?_)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt (regC, ()) hReg1Skip)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt (regC, ()) hReg1Skip)
          fsteps_straight
          refine head_wp_call rfl (hAddLo _ _ _ X fun reg1 hadd1 => ?_)
          fsteps_straight
          have hlnV : f64ValRat (pb.lnWs[j5a.toNat]'hjln) = P.lamNeg cF := by
            rw [getElem_eq_getD pb.lnWs 0#64 hjln rfl]; exact hC_j.2.2.2.1
          have hbNeg : f64ValRat (betaWs[j5a.toNat]'hjb) < 0 :=
            (fcmpLeaf_lt_zero_iff hbjF).mp hbLtB
          exact hJt (reg1, ()) (primalCoordL1_lower_neg cF hbNeg hbjV hlnV hprod hadd1)
        · -- `if (bj > 0 && lp > 0)`
          fsteps_straight
          refine wp_jnz_split (fun hbGtB => ?_) (fun _ => by fsteps_straight; exact hJe1 trivial)
          fsteps_straight
          refine wp_pl_ld_prob 5 ps.pLamPos hm4 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pl_ld_lp j5a hm4 rfl hjlp ?_
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hJe1 trivial)
          fsteps_straight
          refine wp_pl_ld_prob 5 ps.pLamPos hm4 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pl_ld_lp j5a hm4 rfl hjlp ?_
          fsteps_straight
          refine head_wp_call rfl (hMulLo _ _ _ X fun prod hprod => ?_)
          fsteps_straight
          refine wp_join_same (ts := [f64]) (fun xs => P_reg1 xs.1)
            (fun _ (x, ()) hx => by fsteps_straight; exact hJr1 (x, ()) hx) (fun _ hJt => ?_)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt (regC, ()) hReg1Skip)
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_)
            (fun _ => by fsteps_straight; exact hJt (regC, ()) hReg1Skip)
          fsteps_straight
          refine head_wp_call rfl (hAddLo _ _ _ X fun reg1 hadd1 => ?_)
          fsteps_straight
          have hlpV : f64ValRat (pb.lpWs[j5a.toNat]'hjlp) = P.lamPos cF := by
            rw [getElem_eq_getD pb.lpWs 0#64 hjlp rfl]; exact hC_j.2.1
          have hbPos : 0 < f64ValRat (betaWs[j5a.toNat]'hjb) :=
            (fcmpLeaf_gt_zero_iff hbjF).mp hbGtB
          exact hJt (reg1, ()) (primalCoordL1_lower_pos cF hbPos hbjV hlpV hprod hadd1)
    · -- Exit Loop 5a (`j5a = g1`): group penalty!
      have hj5aEq : j5a.toNat = P.g1 gF := eq_of_le_of_not_ult hg1Eq hj5aLe hGeB
      rw [hj5aEq] at hregC hl1C hl2C
      dsimp only
      exact pl_grp_pen_wp hAddLo hMulLo hSqrtLo hQ_ninf hgLt hkdDec hgwV hregC hl1C hl2C
        hregInv ih5

private theorem pl_reg_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr j3 r2_lo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hSqrtLo : Γ.Has "f64_sqrt_lo" f64SqrtLoSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hr2Inv : f64ValRat r2_lo ≤
      rangeSum 0 P.n (fun k => ratSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) k)))
    (hm4 : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs3 aWs3 R m3)
    (hQ_ninf : Q (0xFFF0000000000000#64, ()) m3)
    (hRetFin : ∀ (rWs aWs : List (BitVec 64)) (pLo : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m' →
      ((∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∀ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ →
          f64ValRat pLo ≤ P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ) →
      Q (pLo, ()) m') :
    wp Γ Q X (plRegSlice probPtr j3 r2_lo fun Js5 regLo g g0 g1 kd gw =>
      plGrpInnerSlice probPtr betaPtr regLo g0 g1 kd gw fun j5a regC l1Lo l2sqLo =>
        plGrpPenSlice Js5 g kd gw j5a regC l1Lo l2sqLo) m3 := by
  unfold plRegSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hgL, _, _, _, hGpos, hGzero⟩
  fsteps_straight
  refine head_wp_call rfl (hMulLo _ _ _ X fun fit_lo hfitLo => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hFitFinB => ?_) (fun _ => by fsteps_straight; exact hQ_ninf)
  have hfitF0 : f64IsFinite fit_lo = true :=
    (f64IsFinite_iff_expMask fit_lo).mpr (bne_iff_ne.mp hFitFinB)
  fsteps_straight
  -- Join `fit_lo'` after `if (fit_lo < 0.0) fit_lo = 0.0`
  refine wp_join_same (ts := [f64])
    (fun xs => f64IsFinite xs.1 = true ∧ f64ValRat xs.1 ≤ (1 / 2) * normSq (P.res β))
    (fun _ (fit_lo', ()) ⟨_, hFitBd⟩ => ?_) (fun Jf hJf => ?_)
  · -- Join for `ng = bwen_eff_n_groups(prob)`
    fsteps_straight
    refine wp_join_same (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
      (fun _ (ng, ()) hngEq => ?_) (fun Jng hJng => ?_)
    · -- Loop 5: `while (g < ng)` over blocks
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, f64, i64])
        (fun (_, reg_lo, g, ()) => g.toNat ≤ P.effNg ∧
          f64IsFinite reg_lo = true ∧
          ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ →
            f64ValRat reg_lo ≤
              finSum (fun k : Fin P.effNg =>
                if k.val < g.toNat then P.blockPen k β (sβ k) else 0))
        (fun (_, _, g, ()) => P.effNg - g.toNat)
        (fun J5 hJ5 => ?_) (fun J5 (j5, reg_lo, g, ()) hinv5 ih5 => ?_)
      · fsteps_straight
        refine hJ5 (j3, 0#64, 0#64, ()) ⟨Nat.zero_le _, f64IsFinite_zero, fun sβ _ => ?_⟩
        rw [f64ValRat_zero, finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
        exact Rat.le_refl
      · rcases hinv5 with ⟨hgLe, hregLoF, hregInv⟩
        fsteps_straight
        refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
        · -- Loop 5 body (`g < ng`): 4 group getters + Loop 5a + block penalty
          have hgLt : g.toNat < P.effNg := hngEq ▸ (decide_eq_true_iff.mp hLtB)
          let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
          have hngPosIff : ps.nGroups ≠ 0#64 → 0 < P.ng := fun hne =>
            Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (hPng.trans h0))
          have hng0Iff : ps.nGroups = 0#64 → P.ng = 0 := fun h0 => by rw [← hPng, h0]; rfl
          have hEffLt : ps.nGroups ≠ 0#64 → g.toNat < P.ng := fun hne => by
            have h := hgLt; unfold UnifiedProb.effNg at h
            have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt (hngPosIff hne))
            simp only [hneB, Bool.false_eq_true, ↓reduceIte] at h; exact h
          have hg0OfP0 : P.ng = 0 → gF.val = 0 := fun hP0 => by
            have h := gF.isLt; unfold UnifiedProb.effNg at h
            simp only [hP0, beq_self_eq_true, ↓reduceIte] at h
            exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
          fsteps_straight
          -- Getter 1: `g0 = bwen_grp_start(prob, g)`
          refine wp_join_same (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
            (fun _ (g0, ()) hg0Eq => ?_) (fun Jg0 hJg0 => ?_)
          · -- Getter 2: `g1 = bwen_grp_end(prob, g)`
            fsteps_straight
            refine wp_join_same (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
              (fun _ (g1, ()) hg1Eq => ?_) (fun Jg1 hJg1 => ?_)
            · -- Getter 3: `kd = bwen_grp_kind(prob, g)`
              fsteps_straight
              refine wp_join_same (ts := [i32])
                (fun xs => decodeBlockKind xs.1.toNat = some (P.gKind gF))
                (fun _ (kd, ()) hkdDec => ?_) (fun Jkd hJkd => ?_)
              · -- Getter 4: `gw = bwen_grp_weight(prob, g)`
                fsteps_straight
                refine wp_join_same (ts := [f64])
                  (fun xs => f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
                  (fun _ (gw, ()) ⟨_, hgwV⟩ => ?_) (fun Jgw hJgw => ?_)
                · fsteps_straight
                  dsimp only at hgwV ⊢
                  exact pl_grp_inner_wp hAddLo hMulLo hSqrtLo hVal0 hbetaL hBetaFin hm4
                    hQ_ninf hgLt hg0Eq hg1Eq hkdDec hgwV hregLoF hregInv ih5
                · fsteps_straight
                  refine wp_pl_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
                  fsteps_straight
                  refine wp_jnz_split (fun h0B => ?_) (fun hNeB => ?_)
                  · fsteps_straight
                    have hP0 := hng0Iff (beq_iff_eq.mp h0B)
                    exact hJgw (0#64, ()) ⟨f64IsFinite_zero, by
                      rw [f64ValRat_zero, ((hGzero hP0).2.2 gF).2]⟩
                  · have hne : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hNeB
                    have hPngPos := hngPosIff hne
                    have hgwL := (hgL hPngPos).2.2
                    have hgW : g.toNat < pb.gWws.length := hgwL.symm ▸ hEffLt hne
                    fsteps_straight
                    refine wp_pl_ld_prob 12 ps.pGroupW hm4 rfl (by decide) rfl ?_
                    fsteps_straight
                    refine wp_pl_ld_gW g hm4 hne rfl hgW ?_
                    fsteps_straight
                    exact hJgw _ (by
                      rw [getElem_eq_getD pb.gWws 0#64 hgW rfl]
                      exact ⟨((hGpos hPngPos).2 gF).2.1, ((hGpos hPngPos).2 gF).2.2⟩)
              · fsteps_straight
                refine wp_pl_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_jnz_split (fun h0B => ?_) (fun hNeB => ?_)
                · fsteps_straight
                  have hP0 := hng0Iff (beq_iff_eq.mp h0B)
                  exact hJkd (0#32, ()) (by rw [((hGzero hP0).2.2 gF).1]; rfl)
                · have hne : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hNeB
                  have hPngPos := hngPosIff hne
                  have hgkL := (hgL hPngPos).2.1
                  have hgK : g.toNat < pb.gKindWs.length := hgkL.symm ▸ hEffLt hne
                  fsteps_straight
                  refine wp_pl_ld_prob 11 ps.pGroupKind hm4 rfl (by decide) rfl ?_
                  fsteps_straight
                  refine wp_pl_ld_gKind g hm4 hne rfl hgK ?_
                  fsteps_straight
                  exact hJkd _ (by
                    rw [getElem_eq_getD pb.gKindWs 0#32 hgK rfl]; exact ((hGpos hPngPos).2 gF).1)
            · fsteps_straight
              refine wp_pl_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_jnz_split (fun h0B => ?_) (fun hNeB => ?_)
              · fsteps_straight
                refine wp_pl_ld_prob 1 ps.p hm4 rfl (by decide) rfl ?_
                fsteps_straight
                have hP0 := hng0Iff (beq_iff_eq.mp h0B)
                have hEqS : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                  apply Fin.ext; unfold UnifiedProb.effNg
                  simp only [Fin.val_succ, hg0OfP0 hP0, hP0, beq_self_eq_true, ↓reduceIte]
                exact hJg1 (ps.p, ()) (by unfold UnifiedProb.g1; rw [hEqS, (hGzero hP0).2.1, hPp])
              · have hne : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hNeB
                have hPngPos := hngPosIff hne
                have hgpL := (hgL hPngPos).1
                have hgLtNg := hEffLt hne
                have hg1ToNat : (g + 1#64).toNat = g.toNat + 1 :=
                  bv64_add1_toNat g
                    (lt_pow64_sub1_of_lt_dim (Nat.lt_of_lt_of_le hgLtNg P.hng) P.hp.2)
                have hgP1 : (g + 1#64).toNat < pb.gPtrWs.length :=
                  hg1ToNat.symm ▸ hgpL.symm ▸ Nat.add_lt_add_right hgLtNg 1
                fsteps_straight
                refine wp_pl_ld_prob 10 ps.pGroupPtr hm4 rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_pl_ld_gPtr (g + 1#64) hm4 hne rfl hgP1 ?_
                fsteps_straight
                exact hJg1 _ (by
                  rw [setWidth64_toNat_32,
                    getElem_eq_getD pb.gPtrWs 0#32 hgP1 hg1ToNat]
                  exact (hGpos hPngPos).1 gF.succ)
          · fsteps_straight
            refine wp_pl_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_jnz_split (fun h0B => ?_) (fun hNeB => ?_)
            · fsteps_straight
              have hP0 := hng0Iff (beq_iff_eq.mp h0B)
              have hEq0 : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [hg0OfP0 hP0])
              exact hJg0 (0#64, ()) (by unfold UnifiedProb.g0; rw [hEq0, (hGzero hP0).1]; rfl)
            · have hne : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hNeB
              have hPngPos := hngPosIff hne
              have hgpL := (hgL hPngPos).1
              have hgP0 : g.toNat < pb.gPtrWs.length :=
                hgpL.symm ▸ Nat.lt_succ_of_lt (hEffLt hne)
              fsteps_straight
              refine wp_pl_ld_prob 10 ps.pGroupPtr hm4 rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_pl_ld_gPtr g hm4 hne rfl hgP0 ?_
              fsteps_straight
              exact hJg0 _ (by
                rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgP0 rfl]
                exact (hGpos hPngPos).1 gF.castSucc)
        · -- Exit Loop 5 (`g = ng`): `P_lo = f64_add_lo(fit_lo', reg_lo)`
          have hgEq : g.toNat = P.effNg := eq_of_le_of_not_ult hngEq hgLe hGeB
          fsteps_straight
          refine head_wp_call rfl (hAddLo _ _ _ X fun pLo hpLo => ?_)
          fsteps_straight
          refine wp_jnz_split (fun hFinB => ?_) (fun _ => by fsteps_straight; exact hQ_ninf)
          fsteps_straight
          have hpLoF : f64IsFinite pLo = true :=
            (f64IsFinite_iff_expMask pLo).mpr (bne_iff_ne.mp hFinB)
          rw [hgEq] at hregInv
          exact hRetFin rWs3 aWs3 pLo m3 hrL3 haL3 hm4
            ⟨hBetaFin, hBoxFeas, primalFinal_lower_obj hFitBd hregInv hpLo hpLoF⟩
    · -- Entry of `ng = bwen_eff_n_groups(prob)`
      fsteps_straight
      refine wp_pl_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_split (fun h0B => ?_) (fun hNeB => ?_)
      · fsteps_straight
        have hP0 : P.ng = 0 := by rw [← hPng, beq_iff_eq.mp h0B]; rfl
        exact hJng (1#64, ()) (by
          unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]; rfl)
      · fsteps_straight
        refine wp_pl_ld_prob 2 ps.nGroups hm4 rfl (by decide) rfl ?_
        fsteps_straight
        have hne : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hNeB
        have hPne : (P.ng == 0) = false :=
          beq_false_of_ne fun h => hne (BitVec.eq_of_toNat_eq (hPng.trans h))
        exact hJng (ps.nGroups, ()) (by
          unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; exact hPng)
  · -- Entry of `if (fit_lo < 0.0) fit_lo = 0.0`
    fsteps_straight
    refine wp_jnz_split
      (fun _ => by fsteps_straight; exact hJf (0#64, ()) ⟨f64IsFinite_zero, primalFit_lower_zero⟩)
      (fun _ => by
        fsteps_straight
        exact hJf (fit_lo, ()) ⟨hfitF0, primalFit_lower_finish hr2Inv hfitLo hfitF0⟩)

private theorem pl_fit_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr j3 nnz : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtLo : Γ.Has "f64_sqrt_lo" f64SqrtLoSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hOutFull : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
      P.p nnz.toNat rWs3 aWs3)
    (hm4 : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs3 aWs3 R m3)
    (hQ_ninf : Q (0xFFF0000000000000#64, ()) m3)
    (hRetFin : ∀ (rWs aWs : List (BitVec 64)) (pLo : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m' →
      ((∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∀ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ →
          f64ValRat pLo ≤ P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ) →
      Q (pLo, ()) m') :
    wp Γ Q X (plFitSlice work2nPtr ps.n aPtr nnz fun r2Lo =>
      plRegSlice probPtr j3 r2Lo fun Js5 regLo g g0 g1 kd gw =>
        plGrpInnerSlice probPtr betaPtr regLo g0 g1 kd gw fun j5a regC l1Lo l2sqLo =>
          plGrpPenSlice Js5 g kd gw j5a regC l1Lo l2sqLo) m3 := by
  unfold plFitSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnLt64 : P.n < 2 ^ 64 := lt_pow64_of_le_dim P.hn.2
  have hnnzLeP : nnz.toNat ≤ P.p := hOutFull.2.1
  have hrL3 : rWs3.length = P.n := hOutFull.2.2.1
  have haL3 : aWs3.length = P.n := hOutFull.2.2.2.1
  have hnnzLeDim : nnz.toNat ≤ bwenMaxDim := Nat.le_trans hnnzLeP P.hp.2
  have hnnzMax : nnz.toNat + 1 < 2 ^ 51 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hnnzLeDim 1) (by decide)
  have hnnzAdd1 : (nnz + 1#64).toNat = nnz.toNat + 1 :=
    bv64_add1_toNat nnz (Nat.lt_of_le_of_lt (Nat.add_le_add_right hnnzLeDim 1) (by decide))
  -- Join after `if (nnz > 0ULL)` receiving `(coeff_hi, eta_term_hi)`
  refine wp_join_same (ts := [f64, f64])
    (fun xs => PrimalRumpCoeffs nnz.toNat xs.1 xs.2.1)
    (fun _ (coeff_hi, eta_term_hi, ()) hCoeffs => ?_) (fun Jc hJc => ?_)
  · -- Loop 4: `while (i < n)` accumulating `r2_lo`
    fsteps_straight
    refine wp_loop_inv_same (ts := [i64, f64])
      (fun (i4, r2_lo, ()) => i4.toNat ≤ P.n ∧ f64IsFinite r2_lo = true ∧
        f64ValRat r2_lo ≤ rangeSum 0 i4.toNat (fun k => ratSq (P.res β k)))
      (fun (i4, _, ()) => P.n - i4.toNat)
      (fun J4 hJ4 => ?_) (fun J4 (i4, r2_lo, ()) hinv4 ih4 => ?_)
    · fsteps_straight
      refine hJ4 (0#64, 0#64, ()) ⟨Nat.zero_le _, f64IsFinite_zero, ?_⟩
      change f64ValRat 0#64 ≤ rangeSum 0 0 _
      rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
    · rcases hinv4 with ⟨hi4Le, hr2F, hr2Inv⟩
      fsteps_straight
      refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
      · -- Loop 4 body (`i4 < n`)
        have hi4Lt : i4.toNat < P.n := hPn ▸ (decide_eq_true_iff.mp hLtB)
        have hir : i4.toNat < rWs3.length := hrL3.symm ▸ hi4Lt
        have hia : i4.toNat < aWs3.length := haL3.symm ▸ hi4Lt
        fsteps_straight
        refine wp_pl_ld_r i4 hm4 rfl hir ?_
        fsteps_straight
        refine wp_pl_ld_a i4 hm4 rfl hia ?_
        fsteps_straight
        refine wp_join0_same True (fun _ _ => by fsteps_straight; exact hQ_ninf) (fun J hJ => ?_)
        fsteps_straight
        refine wp_jnz_split (fun hriFinB => ?_) (fun _ => by fsteps_straight; exact hJ trivial)
        fsteps_straight
        refine wp_jnz_split (fun haiFinB => ?_) (fun _ => by fsteps_straight; exact hJ trivial)
        have hriF : f64IsFinite (rWs3[i4.toNat]'hir) = true :=
          (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hriFinB)
        have haiF : f64IsFinite (aWs3[i4.toNat]'hia) = true :=
          (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp haiFinB)
        have hgr : rWs3[i4.toNat]'hir = rWs3.getD i4.toNat 0#64 :=
          getElem_eq_getD rWs3 0#64 hir rfl
        have hga : aWs3[i4.toNat]'hia = aWs3.getD i4.toNat 0#64 :=
          getElem_eq_getD aWs3 0#64 hia rfl
        have hRowI := primalResRowState_at_full hOutFull ⟨i4.toNat, hi4Lt⟩
        rw [← hgr, ← hga] at hRowI
        fsteps_straight
        -- Join `r_abs_lo` after `if (nnz > 0ULL)`
        refine wp_join_same (ts := [f64])
          (fun xs => f64IsFinite xs.1 = true ∧
            (0 ≤ f64ValRat xs.1 →
              ratSq (f64ValRat xs.1) ≤ ratSq (P.res β ⟨i4.toNat, hi4Lt⟩)))
          (fun _ (rAbsLo, ()) ⟨hrAbsF, hrAbsBd⟩ => ?_) (fun Jr hJr => ?_)
        · -- Join `r2_lo'` after `if (r_abs_lo > 0.0)`
          let P_r2 (r2' : BitVec 64) : Prop :=
            f64IsFinite r2' = true ∧
            f64ValRat r2' ≤ rangeSum 0 (i4.toNat + 1) (fun k => ratSq (P.res β k))
          have hSkipR2 : P_r2 r2_lo := ⟨hr2F, primalFit_acc_skip_step hi4Lt hr2Inv⟩
          fsteps_straight
          refine wp_join_same (ts := [f64]) (fun xs => P_r2 xs.1)
            (fun _ (r2', ()) hr2' => ?_) (fun Jr2 hJr2 => ?_)
          · fsteps_straight
            obtain ⟨hi1, hi1Le, hmeas⟩ := bv64_measure_sub1 hi4Lt hPnLt64
            exact ih4 _ hmeas ⟨hi1Le, hr2'.1, hi1.symm ▸ hr2'.2⟩
          · fsteps_straight
            refine wp_jnz_split (fun hrAbsGtB => ?_)
              (fun _ => by fsteps_straight; exact hJr2 (r2_lo, ()) hSkipR2)
            have hrAbsPos : 0 < f64ValRat rAbsLo := (fcmpLeaf_gt_zero_iff hrAbsF).mp hrAbsGtB
            fsteps_straight
            refine head_wp_call rfl (hMulLo _ _ _ X fun sqLo hsqLo => ?_)
            fsteps_straight
            refine wp_join_same (ts := [f64]) (fun xs => P_r2 xs.1)
              (fun _ (x, ()) hx => by fsteps_straight; exact hJr2 (x, ()) hx) (fun _ hJt1 => ?_)
            fsteps_straight
            refine wp_jnz_split (fun _ => ?_)
              (fun _ => by fsteps_straight; exact hJt1 (r2_lo, ()) hSkipR2)
            fsteps_straight
            refine wp_jnz_split (fun _ => ?_)
              (fun _ => by fsteps_straight; exact hJt1 (r2_lo, ()) hSkipR2)
            fsteps_straight
            refine head_wp_call rfl (hAddLo _ _ _ X fun r2New hr2New => ?_)
            fsteps_straight
            refine wp_jnz_split (fun hr2NewFinB => ?_) (fun _ => by fsteps_straight; exact hQ_ninf)
            have hr2NewF : f64IsFinite r2New = true :=
              (f64IsFinite_iff_expMask r2New).mpr (bne_iff_ne.mp hr2NewFinB)
            fsteps_straight
            refine wp_join_same (ts := [f64]) (fun xs => P_r2 xs.1)
              (fun _ (x, ()) hx => by fsteps_straight; exact hJt1 (x, ()) hx) (fun _ hJt2 => ?_)
            fsteps_straight
            refine wp_jnz_split
              (fun _ => by
                fsteps_straight; exact hJt2 (0#64, ()) ⟨f64IsFinite_zero, primalFit_acc_zero_step⟩)
              (fun _ => by
                fsteps_straight
                exact hJt2 (r2New, ()) ⟨hr2NewF, primalFit_acc_lower_step hi4Lt hr2Inv hrAbsBd
                  hrAbsPos hsqLo hr2New hr2NewF⟩)
        · fsteps_straight
          refine wp_jnz_split (fun hPosB => ?_) (fun hZeroB => ?_)
          · have hnnzPos : 1 ≤ nnz.toNat := decide_eq_true_iff.mp hPosB
            fsteps_straight
            refine head_wp_call rfl (hMulHi _ _ _ X fun ca hca => ?_)
            fsteps_straight
            refine head_wp_call rfl (hAddHi _ _ _ X fun errI herrI => ?_)
            fsteps_straight
            refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hQ_ninf)
            fsteps_straight
            refine head_wp_call rfl (hSubLo _ _ _ X fun rAbsLo hrAbsLo => ?_)
            fsteps_straight
            refine wp_jnz_split (fun hrAbsFinB => ?_) (fun _ => by fsteps_straight; exact hQ_ninf)
            fsteps_straight
            have hrAbsF : f64IsFinite rAbsLo = true :=
              (f64IsFinite_iff_expMask rAbsLo).mpr (bne_iff_ne.mp hrAbsFinB)
            exact hJr (rAbsLo, ()) ⟨hrAbsF, primalFitRow_rump_lower_step hnnzPos hnnzMax
              hRowI hCoeffs hriF haiF hca herrI hrAbsLo hrAbsF⟩
          · fsteps_straight
            have hnnz0 : nnz.toNat = 0 :=
              Nat.eq_zero_of_le_zero (Nat.not_lt.mp (decide_eq_false_iff_not.mp hZeroB))
            have hEq0 := primalResRowState_zero_eq (hnnz0 ▸ hRowI) hriF haiF
            refine hJr _ ⟨by rwa [f64IsFinite_fabs], fun _ => ?_⟩
            dsimp only [ivAbsMask] at hEq0
            rw [hEq0.2.2]; exact Rat.le_refl
      · -- Exit Loop 4 (`i4 = P.n`): `fit_lo` + Loop 5
        have hi4Eq : i4.toNat = P.n := eq_of_le_of_not_ult hPn hi4Le hGeB
        rw [hi4Eq] at hr2Inv
        dsimp only
        exact pl_reg_wp hAddLo hMulLo hSqrtLo hVal hbetaL hrL3 haL3 hBetaFin hBoxFeas
          hr2Inv hm4 hQ_ninf hRetFin
  · -- Entry: compute `coeff_hi`, `eta_term_hi` when `nnz > 0ULL`
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hZeroB => ?_)
    · fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ X fun ku_hi hkuHi => ?_)
      fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ X fun two_ku_hi h2kuHi => ?_)
      fsteps_straight
      refine head_wp_call rfl (hSubLo _ _ _ X fun denom_lo hdenLo => ?_)
      fsteps_straight
      refine wp_join0_same True (fun _ _ => by fsteps_straight; exact hQ_ninf) (fun J hJ => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hdenFinB => ?_) (fun _ => by fsteps_straight; exact hJ trivial)
      fsteps_straight
      refine wp_jnz_split (fun hdenGtB => ?_) (fun _ => by fsteps_straight; exact hJ trivial)
      fsteps_straight
      refine head_wp_call rfl (hDivHi _ _ _ X fun coeff_hi hcoeffHi => ?_)
      fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ X fun eta_term_hi hetaHi => ?_)
      fsteps_straight
      have hdenF : f64IsFinite denom_lo = true :=
        (f64IsFinite_iff_expMask denom_lo).mpr (bne_iff_ne.mp hdenFinB)
      have hdenPos : 0 < f64ValRat denom_lo := (fcmpLeaf_gt_zero_iff hdenF).mp hdenGtB
      obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
      obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
      obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
      have hkfExact := uitofp64_exact_lt_2_53 (nnz.toNat + 1)
        (Nat.lt_of_lt_of_le hnnzMax (by decide))
      have hnnzExact := uitofp64_exact_lt_2_53 nnz.toNat
        (Nat.lt_of_le_of_lt hnnzLeDim (by decide))
      change f64ValRat denom_lo ≤
        f64ValRat 0x3FF0000000000000#64 - f64ValRat two_ku_hi at hdenLe
      change f64ValRat 0x4000000000000000#64 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi at h2kuLe
      change f64ValRat (f64OfInt ((nnz + 1#64).toNat : Int)) *
        f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat ku_hi at hkuLe
      rw [f64ValRat_one] at hdenLe
      rw [f64ValRat_two] at h2kuLe
      rw [hnnzAdd1, hkfExact.2, f64ValRat_u64] at hkuLe
      refine hJc (coeff_hi, eta_term_hi, ()) fun _ =>
        ⟨ku_hi, two_ku_hi, denom_lo, hdenPos, hkuLe, h2kuLe, hdenLe,
          fun hcF => (hcoeffHi hcF).2.2.2, fun heF => ?_⟩
      have heLe := (hetaHi heF).2.2
      change f64ValRat (f64OfInt (nnz.toNat : Int)) *
        f64ValRat 1#64 ≤ f64ValRat eta_term_hi at heLe
      rw [hnnzExact.2, f64ValRat_ivEta] at heLe
      exact heLe
    · fsteps_straight
      have hnnz0 : nnz.toNat = 0 :=
        Nat.eq_zero_of_le_zero (Nat.not_lt.mp (decide_eq_false_iff_not.mp hZeroB))
      exact hJc (0#64, 0#64, ()) fun h => absurd (hnnz0 ▸ h) (Nat.lt_irrefl 0)

private theorem pl_res_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs aWs : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtLo : Γ.Has "f64_sqrt_lo" f64SqrtLoSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hInitAll : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64)) 0 0 rWs aWs)
    (hml : PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R ml)
    (hRetNInf : ∀ (rWs aWs : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m' →
      Q (ivNInfBits, ()) m')
    (hRetFin : ∀ (rWs aWs : List (BitVec 64)) (pLo : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m' →
      ((∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∀ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ →
          f64ValRat pLo ≤ P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ) →
      Q (pLo, ()) m') :
    wp Γ Q X (plResSlice probPtr betaPtr work2nPtr ps.n ps.p aPtr fun j3 nnz =>
      plFitSlice work2nPtr ps.n aPtr nnz fun r2Lo =>
        plRegSlice probPtr j3 r2Lo fun Js5 regLo g g0 g1 kd gw =>
          plGrpInnerSlice probPtr betaPtr regLo g0 g1 kd gw fun j5a regC l1Lo l2sqLo =>
            plGrpPenSlice Js5 g kd gw j5a regC l1Lo l2sqLo) ml := by
  unfold plResSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _,
    hxL, _, _, _, _, _, _, _, hX, _, _, _, _⟩
  have hPnLt64 : P.n < 2 ^ 64 := lt_pow64_of_le_dim P.hn.2
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j3, nnz, ()) m3 =>
      ∃ rWs3 aWs3 : List (BitVec 64),
        PrimalResOuterInv P β j3.toNat nnz.toNat rWs3 aWs3 ∧
        PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs3 aWs3 R m3)
    (fun (j3, _, ()) => P.p - j3.toNat)
    (fun J3 hJ3 => ?_) (fun J3 (j3, nnz, ()) m3 hinv3 ih3 => ?_)
  · fsteps_straight
    exact hJ3 (0#64, 0#64, ()) ml ⟨rWs, aWs, hInitAll, hml⟩
  · clear hml
    rcases hinv3 with ⟨rWs3, aWs3, hOut3, hm3⟩
    have hjLe3 : j3.toNat ≤ P.p := hOut3.1
    have hnnzLe3 : nnz.toNat ≤ j3.toNat := hOut3.2.1
    have hrL3 : rWs3.length = P.n := hOut3.2.2.1
    have haL3 : aWs3.length = P.n := hOut3.2.2.2.1
    fsteps_straight
    refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
    · -- Loop 3 body (`j3 < p`)
      have hjLt3 : j3.toNat < P.p := hPp ▸ (decide_eq_true_iff.mp hLtB)
      have hjb3 : j3.toNat < betaWs.length := hbetaL.symm ▸ hjLt3
      have hj1 : (j3 + 1#64).toNat = j3.toNat + 1 :=
        bv64_add1_toNat j3 (lt_pow64_sub1_of_lt_dim hjLt3 P.hp.2)
      fsteps_straight
      refine wp_pl_ld_beta j3 hm3 rfl hjb3 ?_
      fsteps_straight
      refine wp_join_group (ts := [i64])
        (fun (nnz', ()) m' => ∃ rWs' aWs' : List (BitVec 64),
          PrimalResOuterInv P β (j3.toNat + 1) nnz'.toNat rWs' aWs' ∧
          PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs' aWs' R m')
        (fun _ (nnz', ()) m' ⟨rWs', aWs', hOutNext, hmNext⟩ => ?_) (fun J hJ => ?_)
      · fsteps_straight
        exact ih3 (j3 + 1#64, nnz', ()) m' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt3)
          ⟨rWs', aWs', hj1.symm ▸ hOutNext, hmNext⟩
      · fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun hEq0B => ?_)
        · -- Branch `bj != 0.0`: single-way inner row loop `while (k < n)`
          have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 :=
            bv64_add1_toNat nnz (lt_pow64_sub1_of_lt_dim (Nat.lt_of_le_of_lt hnnzLe3 hjLt3) P.hp.2)
          have hgbj : f64ValRat (betaWs[j3.toNat]'hjb3) = β ⟨j3.toNat, hjLt3⟩ := by
            rw [getElem_eq_getD betaWs 0#64 hjb3 rfl]
          fsteps_straight
          refine wp_pl_ld_prob 3 ps.pX hm3 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_loop_inv_mu (ts := [i64])
            (fun (kt, ()) m3b =>
              kt.toNat ≤ P.n ∧
              ∃ rWt aWt : List (BitVec 64),
                PrimalResColInnerInv P β j3.toNat nnz.toNat kt.toNat rWt aWt ∧
                PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWt aWt R m3b)
            (fun (kt, ()) => P.n - kt.toNat)
            (fun J3b hJ3b => ?_) (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
          · fsteps_straight
            exact hJ3b (0#64, ()) m3 ⟨Nat.zero_le _, rWs3, aWs3,
              primalResColInnerInv_of_outer hOut3, hm3⟩
          · clear hm3
            rcases hinv3b with ⟨hktLe, rWt, aWt, hColT, hm3b⟩
            have hrWtL : rWt.length = P.n := hColT.1
            have haWtL : aWt.length = P.n := hColT.2.1
            fsteps_straight
            refine wp_jnz_split (fun hktLtB => ?_) (fun hktGeB => ?_)
            · have hktLt : kt.toNat < P.n := hPn ▸ (decide_eq_true_iff.mp hktLtB)
              have hxIdx : j3.toNat * ps.n.toNat + kt.toNat < pb.xWs.length :=
                hPn.symm ▸ x_idx_lt hxL hjLt3 hktLt
              have hktR : kt.toNat < rWt.length := hrWtL.symm ▸ hktLt
              have hktA : kt.toNat < aWt.length := haWtL.symm ▸ hktLt
              fsteps_straight
              refine wp_pl_ld_x j3 kt hm3b rfl hxIdx ?_
              fsteps_straight
              rename_i pk hpk
              refine wp_pl_ld_r kt hm3b rfl hktR ?_
              fsteps_straight
              rename_i rk hrk
              refine wp_pl_st_r kt hm3b rfl hktR fun m3c hm3c => ?_
              fsteps_straight
              refine wp_pl_ld_a kt hm3c rfl hktA ?_
              fsteps_straight
              rename_i ak hak
              refine wp_pl_st_a kt hm3c rfl hktA fun m3d hm3d => ?_
              fsteps_straight
              obtain ⟨hkt1, hkt1Le, hmeas⟩ := bv64_measure_sub1 hktLt hPnLt64
              have hgr := getElem_eq_getD rWt 0#64 hktR rfl
              have hga := getElem_eq_getD aWt 0#64 hktA rfl
              have hgx : f64ValRat (pb.xWs[j3.toNat * ps.n.toNat + kt.toNat]'hxIdx) =
                  P.X ⟨kt.toNat, hktLt⟩ ⟨j3.toNat, hjLt3⟩ := by
                rw [getElem_eq_getD pb.xWs 0#64 hxIdx (by rw [hPn])]
                exact (hX ⟨kt.toNat, hktLt⟩ ⟨j3.toNat, hjLt3⟩).2
              rw [hgr] at hrk; rw [hga] at hak
              have hStep1 := primalResColInnerInv_step1 hjLt3 hktLt hColT hgx hgbj hpk hrk hak
              exact ih3b (kt + 1#64, ()) m3d hmeas ⟨hkt1Le, _, _, hkt1.symm ▸ hStep1, hm3d⟩
            · have hktEq : kt.toNat = P.n := eq_of_le_of_not_ult hPn hktLe hktGeB
              have hDone := primalResOuterInv_of_col_done hjLt3 hnnzLe3 (hktEq ▸ hColT)
              fsteps_straight
              exact hJ (nnz + 1#64, ()) m3b ⟨rWt, aWt, hnnz1.symm ▸ hDone, hm3b⟩
        · -- Branch `bj == 0.0`
          fsteps_straight
          have hbjF := hBetaFin ⟨j3.toNat, hjLt3⟩
          have hgb : betaWs[j3.toNat]'hjb3 = betaWs.getD j3.toNat 0#64 :=
            getElem_eq_getD betaWs 0#64 hjb3 rfl
          have hbj0 : β ⟨j3.toNat, hjLt3⟩ = 0 := by
            by_cases h0 : β ⟨j3.toNat, hjLt3⟩ = 0
            · exact h0
            · exfalso
              have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
              rw [hgb] at hEq0B
              exact Bool.false_ne_true (hEq0B.symm.trans h1)
          exact hJ (nnz, ()) m3 ⟨rWs3, aWs3, primalResOuterInv_step_zero hjLt3 hOut3 hbj0, hm3⟩
    · -- Exit Loop 3 (`j3 = P.p`): Rump coefficients + Loop 4 + Loop 5
      have hj3Eq : j3.toNat = P.p := eq_of_le_of_not_ult hPp hjLe3 hGeB
      have hOutFull : PrimalResOuterInv P β P.p nnz.toNat rWs3 aWs3 := hj3Eq ▸ hOut3
      have hQ_ninf : Q (0xFFF0000000000000#64, ()) m3 := hRetNInf rWs3 aWs3 m3 hrL3 haL3 hm3
      dsimp only
      exact pl_fit_wp hAddLo hAddHi hSubLo hMulLo hMulHi hDivHi hSqrtLo hVal0 hbetaL
        hBetaFin hBoxFeas hOutFull hm3 hQ_ninf hRetFin

/-- `bwen_vsolv_primal_lower` satisfies `bwenVsolvPrimalLowerSpec` with zero `sorry`. -/
public theorem bwen_vsolv_primal_lower_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtLo : Γ.Has "f64_sqrt_lo" f64SqrtLoSpec) :
    ∀ xs m Q X, bwenVsolvPrimalLowerSpec xs m Q X →
      Func.wp Γ bwen_vsolv_primal_lower_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, w2nWs, R, hm, hVal, hbetaL, hw2nL, hQ⟩
  refine func_wp_eq (pl_decomp probPtr betaPtr work2nPtr) ?_
  unfold plHeadSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _,
    _, hyL, _, _, _, hloL, hhiL, _, _, hY, hC, _, _⟩
  have h2nLe : P.n ≤ w2nWs.length := by
    rw [hw2nL, Nat.two_mul]; exact Nat.le_add_right P.n P.n
  let rWs0 : List (BitVec 64) := w2nWs.take P.n
  let aWs0 : List (BitVec 64) := w2nWs.drop P.n
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le h2nLe
  have haWs0L : aWs0.length = P.n := by
    rw [List.length_drop, hw2nL, Nat.two_mul, Nat.add_sub_cancel]
  have hmUnf0 : PlMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) ps pb
      betaWs rWs0 aWs0 R mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
    rw [array64_split_at work2nPtr w2nWs P.n h2nLe,
      (addr_mul8 work2nPtr ps.n P.n hPn).symm] at hm
    exact sep_pl_of_prob hm
  clear hm
  fsteps_straight
  refine wp_pl_ld_prob 0 ps.n hmUnf0 (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_pl_ld_prob 1 ps.p hmUnf0 rfl (by decide) rfl ?_
  fsteps_straight
  generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
  have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
    (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
  have hRetNInf : ∀ (rWs aWs : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m' →
      Q (ivNInfBits, ()) m' := by
    intro rWs aWs m' hrL haL hm'
    refine hQ ivNInfBits (rWs ++ aWs) m'
      (by rw [List.length_append, hrL, haL, Nat.two_mul]) ?_
      (fun h => by rw [f64IsFinite_ninf] at h; cases h)
    unfold ProbMem BwenProbMem BwenProbStruct.toWords
    rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
    exact sep_prob_of_pl hm'
  have hRetFin : ∀ (rWs aWs : List (BitVec 64)) (pLo : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R m' →
      ((∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas β ∧
        ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ → f64ValRat pLo ≤ P.unifiedObj β sβ) →
      Q (pLo, ()) m' := by
    intro rWs aWs pLo m' hrL haL hm' hres
    refine hQ pLo (rWs ++ aWs) m'
      (by rw [List.length_append, hrL, haL, Nat.two_mul]) ?_ (fun _ => hres)
    unfold ProbMem BwenProbMem BwenProbStruct.toWords
    rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
    exact sep_prob_of_pl hm'
  -- Loop 1: verify finiteness + box feasibility of `beta[0..p)`
  refine wp_loop_inv_same (ts := [i64])
    (fun (j, ()) => j.toNat ≤ P.p ∧
      ∀ c : Fin P.p, c.val < j.toNat →
        f64IsFinite (betaWs.getD c.val 0#64) = true ∧
        loSat (P.lo c) (β c) ∧ hiSat (P.hi c) (β c))
    (fun (j, ()) => P.p - j.toNat)
    (fun Jb hJb => ?_) (fun Jb (j, ()) hinvB ihB => ?_)
  · fsteps_straight
    exact hJb (0#64, ()) ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rcases hinvB with ⟨hjLe, hfeas⟩
    fsteps_straight
    refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
    · -- Loop 1 body: `if (!iv_is_finite(bj) || !(lo <= bj && bj <= hi))`
      have hjLt : j.toNat < P.p := hPp ▸ (decide_eq_true_iff.mp hLtB)
      have hjb : j.toNat < betaWs.length := hbetaL.symm ▸ hjLt
      have hjlo : j.toNat < pb.loWs.length := hloL.symm ▸ hjLt
      have hjhi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
      fsteps_straight
      refine wp_pl_ld_beta j hmUnf0 rfl hjb ?_
      fsteps_straight
      refine wp_join0_same True
        (fun _ _ => by fsteps_straight; exact hRetNInf rWs0 aWs0 mem hrWs0L haWs0L hmUnf0)
        (fun J hJ => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hFinB => ?_) (fun _ => by fsteps_straight; exact hJ trivial)
      fsteps_straight
      refine wp_pl_ld_prob 8 ps.pLo hmUnf0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pl_ld_lo j hmUnf0 rfl hjlo ?_
      fsteps_straight
      refine wp_jnz_split (fun hLoLeB => ?_) (fun _ => by fsteps_straight; exact hJ trivial)
      fsteps_straight
      refine wp_pl_ld_prob 9 ps.pHi hmUnf0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_pl_ld_hi j hmUnf0 rfl hjhi ?_
      fsteps_straight
      refine wp_jnz_split (fun hHiLeB => ?_) (fun _ => by fsteps_straight; exact hJ trivial)
      fsteps_straight
      have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
        bv64_add1_toNat j (lt_pow64_sub1_of_lt_dim hjLt P.hp.2)
      refine ihB (j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        ⟨by rw [hj1]; exact hjLt, fun c hc => ?_⟩
      rw [hj1] at hc
      by_cases hcj : c.val = j.toNat
      · have hcEq : c = ⟨j.toNat, hjLt⟩ := Fin.ext hcj; subst hcEq
        have hgb : betaWs[j.toNat]'hjb = betaWs.getD j.toNat 0#64 :=
          getElem_eq_getD betaWs 0#64 hjb rfl
        have hglo : pb.loWs[j.toNat]'hjlo = pb.loWs.getD j.toNat 0#64 :=
          getElem_eq_getD pb.loWs 0#64 hjlo rfl
        have hghi : pb.hiWs[j.toNat]'hjhi = pb.hiWs.getD j.toNat 0#64 :=
          getElem_eq_getD pb.hiWs 0#64 hjhi rfl
        have hbf : f64IsFinite (betaWs.getD j.toNat 0#64) = true :=
          hgb ▸ (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hFinB)
        have hlo : loSat (P.lo ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) :=
          loSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.1 hbf (hglo ▸ hgb ▸ hLoLeB)
        have hhi : hiSat (P.hi ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) :=
          hiSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.2 hbf (hghi ▸ hgb ▸ hHiLeB)
        exact ⟨hbf, hlo, hhi⟩
      · exact hfeas c (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) hcj)
    · -- Exit Loop 1 (`j = P.p`): Loop 2 initializes `r_hat[i] = y[i]`, `abs_hat[i] = |y[i]|`
      have hjEq : j.toNat = P.p := eq_of_le_of_not_ult hPp hjLe hGeB
      have hBoxFeas : P.BoxFeas β := fun c => (hfeas c (by rw [hjEq]; exact c.isLt)).2
      have hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true :=
        fun c => (hfeas c (by rw [hjEq]; exact c.isLt)).1
      fsteps_straight
      refine wp_loop_inv_mu (ts := [i64])
        (fun (i, ()) ml => i.toNat ≤ P.n ∧
          ∃ rWs aWs : List (BitVec 64),
            rWs.length = P.n ∧ aWs.length = P.n ∧
            PlMem probPtr betaPtr work2nPtr aPtr ps pb betaWs rWs aWs R ml ∧
            ∀ k : Fin P.n, k.val < i.toNat →
              rWs.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
              aWs.getD k.val 0#64 = (pb.yWs.getD k.val 0#64) &&& ivAbsMask)
        (fun (i, ()) => P.n - i.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (i, ()) ml hinv2 ih2 => ?_)
      · fsteps_straight
        exact hJ2 (0#64, ()) mem ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L, hmUnf0,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · clear hmUnf0
        rcases hinv2 with ⟨hiLe, rWs, aWs, hrL, haL, hml, hinit⟩
        fsteps_straight
        refine wp_jnz_split (fun hLt2B => ?_) (fun hGe2B => ?_)
        · have hiLt : i.toNat < P.n := hPn ▸ (decide_eq_true_iff.mp hLt2B)
          have hiy : i.toNat < pb.yWs.length := hyL.symm ▸ hiLt
          have hir : i.toNat < rWs.length := hrL.symm ▸ hiLt
          have hia : i.toNat < aWs.length := haL.symm ▸ hiLt
          fsteps_straight
          refine wp_pl_ld_prob 4 ps.pY hml rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_pl_ld_y i hml rfl hiy ?_
          fsteps_straight
          refine wp_pl_st_r i hml rfl hir fun ml1 hml1 => ?_
          fsteps_straight
          refine wp_pl_st_a i hml1 rfl hia fun ml2 hml2 => ?_
          fsteps_straight
          have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
            bv64_add1_toNat i (lt_pow64_sub1_of_lt_dim hiLt P.hn.2)
          refine ih2 (i + 1#64, ()) ml2 (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
            ⟨by rw [hi1]; exact hiLt,
              rWs.set i.toNat (pb.yWs[i.toNat]'hiy),
              aWs.set i.toNat ((pb.yWs[i.toNat]'hiy) &&& ivAbsMask),
              (List.length_set).trans hrL, (List.length_set).trans haL, hml2, fun k hk => ?_⟩
          rw [hi1] at hk
          by_cases hki : k.val = i.toNat
          · rw [hki, getD_set_self rWs i.toNat _ 0#64 hir,
              getD_set_self aWs i.toNat _ 0#64 hia,
              getElem_eq_getD pb.yWs 0#64 hiy rfl]
            exact ⟨rfl, rfl⟩
          · rw [getD_set_ne rWs i.toNat k.val _ 0#64 hki,
              getD_set_ne aWs i.toNat k.val _ 0#64 hki]
            exact hinit k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)
        · -- Exit Loop 2 (`i = P.n`): enter Loop 3 (`j < p`)
          have hiEq : i.toNat = P.n := eq_of_le_of_not_ult hPn hiLe hGe2B
          have hInitAll : PrimalResOuterInv P β 0 0 rWs aWs :=
            primalResOuterInv_of_init hrL haL (fun k => (hY k).2)
              (fun k => hinit k (by rw [hiEq]; exact k.isLt))
          dsimp only
          exact pl_res_wp hAddLo hAddHi hSubLo hMulLo hMulHi hDivHi hSqrtLo hVal0 hbetaL
            hBetaFin hBoxFeas hInitAll hml hRetNInf hRetFin

#assert_std3 bwen_vsolv_primal_lower_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrimalLower
