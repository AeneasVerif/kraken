/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.PrimalLower`: Verified WP Proof for `bwen_vsolv_primal_lower` (`<= std3`)

Verifies `bwen_vsolv_primal_lower` (`bwen_verified_solver.h:190-375`) with zero `sorry`:
1. Reuses the sparse-residual Rump invariants and `primalResRowState_rump_lower` exported by
   `Checker.PrimalUpper` across the single-way inner row loop (`k < n`).
2. Pure subnormal-safe nonnegative-clamped lower-bound step lemmas for the fit term, asymmetric L1,
   quadratic `rho`, `ELITIST` block penalty, and zero-Real `GROUP_SGL` block penalty via
   `f64_sqrt_lo` + `rat_le_of_ratSq_le_of_nonneg`.
3. Full FrameCalc WP theorem `bwen_vsolv_primal_lower_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrimalLower

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Box-Feasibility, Fit-Term, Block-Penalty, & Join Helpers -/

private theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private theorem wp_join0_same_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join0_same P hbody hentry

private theorem loSat_of_fcmp_le {wLo bj : BitVec 64} {lo : Option Rat}
    (hdec : decodeLoBound wLo = some lo) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d wLo bj = true) : loSat lo (f64ValRat bj) := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite wLo = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    subst hdec; unfold loSat
    exact (fcmpLeaf_eq_rat_le hf hbF).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · simp only [Option.some.injEq] at hdec; subst hdec; trivial
    · cases hdec

private theorem hiSat_of_fcmp_le {wHi bj : BitVec 64} {hi : Option Rat}
    (hdec : decodeHiBound wHi = some hi) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d bj wHi = true) : hiSat hi (f64ValRat bj) := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite wHi = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    subst hdec; unfold hiSat
    exact (fcmpLeaf_eq_rat_le hbF hf).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · simp only [Option.some.injEq] at hdec; subst hdec; trivial
    · cases hdec

private theorem finSum_prefix_step {m : Nat} (g : Nat) (hg : g < m)
    (f : Fin m → Rat) :
    finSum (fun k : Fin m => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin m => if k.val < g then f k else 0) + f ⟨g, hg⟩ := by
  rw [← finSum_ite_eq ⟨g, hg⟩ (f ⟨g, hg⟩), ← finSum_add]
  refine finSum_congr fun k => ?_
  by_cases hkg : k = ⟨g, hg⟩
  · subst hkg; simp; grind
  · have hne : k.val ≠ g := fun h => hkg (Fin.ext h)
    by_cases hlt : k.val < g
    · simp [hlt, show k.val < g + 1 by omega, hkg]; grind
    · simp [hlt, show ¬(k.val < g + 1) by omega, hkg]; grind

private theorem bwen_gkind_decode_cases {kd : BitVec 32} {kind : BlockKind}
    (hdec : decodeBlockKind kd.toNat = some kind) :
    (kd = 1#32 ↔ kind = .elitist) ∧ (kd = 2#32 ↔ kind = .groupSgl) ∧
    (kd ≠ 1#32 → kd ≠ 2#32 → kind = .bwen) := by
  unfold decodeBlockKind at hdec
  match h : kd.toNat with
  | 0 =>
    rw [h] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
    have hkd : kd = 0#32 := BitVec.eq_of_toNat_eq h
    subst hkd; decide
  | 1 =>
    rw [h] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
    have hkd : kd = 1#32 := BitVec.eq_of_toNat_eq h
    subst hkd; decide
  | 2 =>
    rw [h] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
    have hkd : kd = 2#32 := BitVec.eq_of_toNat_eq h
    subst hkd; decide
  | _ + 3 => rw [h] at hdec; cases hdec

private theorem bv64_measure_sub1 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 ∧ (x + 1).toNat ≤ n ∧ n - (x + 1).toNat < n - x.toNat := by
  have h1 := bv64_add1_toNat x (by omega)
  exact ⟨h1, by rw [h1]; omega, by rw [h1]; omega⟩

private theorem nat_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnot : ¬a < b) : a = b := by
  omega

private theorem primal_effNg_lt64 (P : UnifiedProb) : P.effNg < 2 ^ 64 := by
  unfold UnifiedProb.effNg; have := P.hng; have := P.hp.2; unfold bwenMaxDim at this
  split <;> omega

private def PrimalRumpCoeffs (nnz : Nat) (coeff_hi eta_term_hi : BitVec 64) : Prop :=
  0 < nnz →
    ∃ ku_hi two_ku_hi denom_lo : BitVec 64,
      0 < f64ValRat denom_lo ∧
      ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi ∧
      2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi ∧
      f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi ∧
      (f64IsFinite coeff_hi = true → f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi) ∧
      (f64IsFinite eta_term_hi = true → (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)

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
    hCoeffs (by omega)
  obtain ⟨_, herrF, hrabsLe⟩ := hrabs hrAbsF
  obtain ⟨hcaF, hetaF, herrLe⟩ := herr herrF
  obtain ⟨hcoeffF, _, hcaLe⟩ := hca hcaF
  rw [ivAbsMask, f64ValRat_fabs] at hrabsLe
  exact (primalResRowState_rump_lower hnnz1 hnnzMax hRow hrF haF hku h2ku hden hdenPos
    (hcoeff hcoeffF) (heta hetaF) (by grind) hrabsLe).2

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
  have h2 := hRow (by grind)
  have hsqLe' : f64ValRat sq ≤ ratSq (f64ValRat rAbsLo) := hsqLe
  rw [rangeSum_step (Nat.zero_le i) hi]; grind

private theorem primalFit_acc_skip_step {P : UnifiedProb} {β : RVec P.p} {i : Nat} (hi : i < P.n)
    {r2Old : BitVec 64}
    (hPrev : f64ValRat r2Old ≤ rangeSum 0 i (fun k => ratSq (P.res β k))) :
    f64ValRat r2Old ≤ rangeSum 0 (i + 1) (fun k => ratSq (P.res β k)) := by
  rw [rangeSum_step (Nat.zero_le i) hi]
  have hnn := ratSq_nonneg (P.res β ⟨i, hi⟩)
  grind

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
  unfold normSq; grind

private theorem primalFit_lower_zero {P : UnifiedProb} {β : RVec P.p} :
    f64ValRat 0#64 ≤ (1 / 2) * normSq (P.res β) := by
  rw [f64ValRat_zero]
  have hnn : 0 ≤ normSq (P.res β) := finSum_nonneg fun k => ratSq_nonneg (P.res β k)
  exact Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) hnn

private theorem penCoord_l1_nonneg (P : UnifiedProb) (β : RVec P.p) (c : Fin P.p) :
    0 ≤ P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c) := by
  have hp : 0 ≤ ratPosPart (β c) := by unfold ratPosPart; split <;> grind
  have hn : 0 ≤ ratNegPart (β c) := by unfold ratNegPart; split <;> grind
  have h1 := Rat.mul_nonneg (P.hlamPos c) hp
  have h2 := Rat.mul_nonneg (P.hlamNeg c) hn
  grind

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
  have h1 : 0 ≤ β c := by grind
  have h2 : ¬(β c ≤ 0) := by grind
  simp only [h1, h2, ↓reduceIte]; grind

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
  have h1 : ¬(0 ≤ β c) := by grind
  have h2 : β c ≤ 0 := by grind
  simp only [h1, h2, ↓reduceIte]; grind

private theorem primalCoordL1_lower_skip {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {reg0 : BitVec 64} (_h0F : f64IsFinite reg0 = true) :
    f64ValRat reg0 ≤
      f64ValRat reg0 + (P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c)) := by
  have hnn := penCoord_l1_nonneg P β c; grind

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
  have h2 := Rat.mul_le_mul_of_nonneg_left (show f64ValRat rb2 ≤ P.rho c * (β c * β c) by grind)
    hhalfNN
  refine ⟨h1F, ?_⟩
  unfold ratSq; grind

private theorem primalCoordRho_lower_skip {P : UnifiedProb} {β : RVec P.p} (c : Fin P.p)
    {reg1 : BitVec 64} (h1F : f64IsFinite reg1 = true) :
    f64IsFinite reg1 = true ∧
    f64ValRat reg1 ≤ f64ValRat reg1 + (P.rho c / 2) * ratSq (β c) := by
  have hnn := penCoord_rho_nonneg P β c
  exact ⟨h1F, by grind⟩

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
  exact ⟨hNewF, by grind, by grind⟩

private theorem primalL1_lower_skip_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {l1Old : BitVec 64}
    (hPrev : f64IsFinite l1Old = true ∧ 0 ≤ f64ValRat l1Old ∧
      f64ValRat l1Old ≤ rangeSum g0 j (fun c => (β c).abs)) :
    f64IsFinite l1Old = true ∧ 0 ≤ f64ValRat l1Old ∧
    f64ValRat l1Old ≤ rangeSum g0 (j + 1) (fun c => (β c).abs) := by
  rw [rangeSum_step hg0 hj]
  have hnn := rat_abs_nonneg (β ⟨j, hj⟩)
  exact ⟨hPrev.1, hPrev.2.1, by grind⟩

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
  exact ⟨hNewF, by grind, by grind⟩

private theorem primalL2_lower_skip_step {P : UnifiedProb} {β : RVec P.p} {g0 j : Nat}
    (hg0 : g0 ≤ j) (hj : j < P.p) {l2Old : BitVec 64}
    (hPrev : f64IsFinite l2Old = true ∧ 0 ≤ f64ValRat l2Old ∧
      f64ValRat l2Old ≤ rangeSum g0 j (fun c => ratSq (β c))) :
    f64IsFinite l2Old = true ∧ 0 ≤ f64ValRat l2Old ∧
    f64ValRat l2Old ≤ rangeSum g0 (j + 1) (fun c => ratSq (β c)) := by
  rw [rangeSum_step hg0 hj]
  have hnn := ratSq_nonneg (β ⟨j, hj⟩)
  exact ⟨hPrev.1, hPrev.2.1, by grind⟩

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
  rw [hpen]; grind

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
    unfold ratSq; grind
  rw [hgwEq] at hgwLe; rw [f64ValRat_half] at hhalfLe
  have h1 := Rat.mul_le_mul_of_nonneg_left hSqLe (P.hgWeight gF)
  have hhalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (show f64ValRat gwL1Sq ≤
      P.gWeight gF * ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) by grind)
    hhalfNN
  unfold UnifiedProb.blockPen; rw [hkind]; grind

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
  have hsnLe : f64ValRat sqBit ≤ s_g := rat_le_of_ratSq_le_of_nonneg hSqNN hs0 (by grind)
  rw [hgwEq] at hgwLe
  have h1 := Rat.mul_le_mul_of_nonneg_left hsnLe (P.hgWeight gF)
  unfold UnifiedProb.blockPen; rw [hkind]; grind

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
    grind
  | groupSgl =>
    have h1 := Rat.mul_nonneg (P.hgWeight gF) hs0
    grind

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
  grind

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
  unfold UnifiedProb.unifiedObj; grind

/-! ## 2. FrameCalc WP Proof for `bwen_vsolv_primal_lower` -/

set_option maxHeartbeats 2400000 in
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
  unfold Func.wp bwen_vsolv_primal_lower_body
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  rcases hVal with ⟨hPn, hPp, hPng, _, _, _, _, _, _, _, _,
    hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL, hX, hY, hC, hGpos, hGzero⟩
  have hn1 : 1 ≤ P.n := P.hn.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hp1 : 1 ≤ P.p := P.hp.1
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hngLe : P.ng ≤ P.p := P.hng
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPnLt64 : P.n < 2 ^ 64 := by omega
  have hPpLt64 : P.p < 2 ^ 64 := by omega
  have hEffLt64 : P.effNg < 2 ^ 64 := primal_effNg_lt64 P
  let rWs0 : List (BitVec 64) := w2nWs.take P.n
  let aWs0 : List (BitVec 64) := w2nWs.drop P.n
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le (by omega)
  have haWs0L : aWs0.length = P.n := by simp [aWs0, hw2nL]; omega
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
         array (t := i32) ps.pGroupKind pb.gKindWs ⋆
         array64 ps.pGroupW pb.gWws
  have hmUnf0 :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        grpMem ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rWs0 ⋆ array64 (work2nPtr + ps.n * 8#64) aWs0 ⋆ R) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
    rw [array64_split_at work2nPtr w2nWs P.n (by omega),
      (addr_mul8 work2nPtr ps.n P.n hPn).symm] at hm
    exact sep_cast hm (by dsimp only [grpMem, rWs0, aWs0]; ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
      have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
        (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
      have hmUnf := hmUnf0; clear hmUnf0
      have hRetNInf : ∀ (rWs aWs : List (BitVec 64)) (m' : Mem 64),
          rWs.length = P.n → aWs.length = P.n →
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            grpMem ⋆ array64 betaPtr betaWs ⋆
            array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R) m' →
          Q (ivNInfBits, ()) m' := by
        intro rWs aWs m' hrL haL hm'
        refine hQ ivNInfBits (rWs ++ aWs) m' (by simp [hrL, haL]; omega) ?_
          (fun h => by rw [f64IsFinite_ninf] at h; cases h)
        unfold ProbMem BwenProbMem BwenProbStruct.toWords
        rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
        exact sep_cast hm' (by dsimp only [grpMem]; ac_rfl)
      have hRetFin : ∀ (rWs aWs : List (BitVec 64)) (pLo : BitVec 64) (m' : Mem 64),
          rWs.length = P.n → aWs.length = P.n →
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            grpMem ⋆ array64 betaPtr betaWs ⋆
            array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R) m' →
          ((∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
            P.BoxFeas β ∧
            ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ → f64ValRat pLo ≤ P.unifiedObj β sβ) →
          Q (pLo, ()) m' := by
        intro rWs aWs pLo m' hrL haL hm' hres
        refine hQ pLo (rWs ++ aWs) m' (by simp [hrL, haL]; omega) ?_ (fun _ => hres)
        unfold ProbMem BwenProbMem BwenProbStruct.toWords
        rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
        exact sep_cast hm' (by dsimp only [grpMem]; ac_rfl)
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
                  dsimp only [ivNInfBits] at hRetNInf
                  exact hRetNInf rWs0 aWs0 _ hrWs0L haWs0L (by framecalc)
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
                grpMem ⋆ array64 betaPtr betaWs ⋆ R) := ⟨_, rfl⟩
          have hmL2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs0 ⋆ array64 aPtr aWs0 ⋆ R_l2) mem := by
            rw [hRl2Def]; exact sep_cast hmUnf (by ac_rfl)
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
              obtain ⟨R_l3, hRl3Def⟩ : ∃ R_l3 : Mem 64 → Prop,
                  R_l3 = (array64 ps.pY pb.yWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    grpMem ⋆ R) := ⟨_, rfl⟩
              have hmL3 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                    ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
                    ps.pGroupKind, ps.pGroupW] ⋆
                  array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                  array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := by
                rw [hRl2Def] at hml; rw [hRl3Def]; exact sep_cast hml (by ac_rfl)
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
                    have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64))
                        (m' : Mem 64),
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
                      · -- Branch `bj != 0.0`: single-way inner row loop `while (k < n)`
                        ftactic =>
                          have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 :=
                            bv64_add1_toNat nnz (by omega)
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
                              f64ValRat (xjWs[idx]'(by omega)) =
                                P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩ := by
                            intro idx hi
                            have hget : xjWs[idx]'(by omega) =
                                pb.xWs.getD (xjOff + idx) 0#64 := by
                              simp only [hxjWsDef, List.getElem_take, List.getElem_drop]
                              exact getElem_eq_getD pb.xWs 0#64 (by omega) rfl
                            rw [hget]; exact (hX ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩).2
                          have hgbj : f64ValRat (betaWs[j3.toNat]'(by omega)) =
                              β ⟨j3.toNat, hjLt3⟩ := by
                            rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]
                          refine wp_loop_inv_mu (ts := [i64])
                            (fun (kt, ()) m3b =>
                              kt.toNat ≤ P.n ∧
                              ∃ rWt aWt : List (BitVec 64),
                                PrimalResColInnerInv P β j3.toNat nnz.toNat kt.toNat rWt aWt ∧
                                (array64 xjPtr xjWs ⋆
                                  array64 work2nPtr rWt ⋆
                                  array64 aPtr aWt ⋆ R_in) m3b)
                            (fun (kt, ()) => P.n - kt.toNat)
                            (fun J3b hJ3b => ?_) (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
                          · sym =>
                              fsteps
                              tactic =>
                                exact ⟨Nat.zero_le _, rWs3, aWs3,
                                  primalResColInnerInv_of_outer hOut3, hmIn0⟩
                          clear hmIn0
                          rcases hinv3b with ⟨hktLe, rWt, aWt, hColT, hm3b⟩
                          have hrWtL : rWt.length = P.n := hColT.1
                          have haWtL : aWt.length = P.n := hColT.2.1
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hktLt : kt.toNat < P.n := hPn ▸ (by assumption)
                                exact (bv64_measure_sub1 hktLt hPnLt64).2.2
                            · tactic =>
                                rename_i pk hpk rk hrk _ pr hpr _ _
                                  hak _ pa hpa _ hmFin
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
                                exact ⟨hkt1Le, _, _, hkt1.symm ▸ hStep1,
                                  sep_cast hmFin (by ac_rfl)⟩
                            -- Exit inner loop (`kt = P.n`): rejoin outer Loop 3
                            tactic =>
                              have hktNot : ¬kt.toNat < P.n := hPn ▸ (by assumption)
                              have hktEq : kt.toNat = P.n := nat_eq_of_le_not_lt hktLe hktNot
                              have hDone := primalResOuterInv_of_col_done
                                hjLt3 hnnzLe3 (hktEq ▸ hColT)
                              have hmBack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX,
                                    ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                    ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                                  array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                                  array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_l3) m3b := by
                                rw [hSliceEq]; rw [hRinDef] at hm3b
                                exact sep_cast hm3b (by ac_rfl)
                              exact hJcolOk (nnz + 1#64) rWt aWt m3b
                                (hnnz1.symm ▸ hDone) hmBack
                      · -- Branch `bj == 0.0`: zero column, `β j = 0`, `nnz` unchanged
                        tactic =>
                          have hbjF := hBetaFin ⟨j3.toNat, hjLt3⟩
                          have hgb : betaWs[j3.toNat]'(by omega) =
                              betaWs.getD j3.toNat 0#64 :=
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
                          exact hJcolOk nnz rWs3 aWs3 m3
                            (primalResOuterInv_step_zero hjLt3 hOut3 hbj0) hm3
                -- Exit Loop 3 (`j3 = P.p`): Rump coefficients + Loop 4 + Loop 5
                ftactic =>
                  have hj3Eq : j3.toNat = P.p := by omega
                  have hOutFull : PrimalResOuterInv P β P.p nnz.toNat rWs3 aWs3 := hj3Eq ▸ hOut3
                  have hnnzLeP : nnz.toNat ≤ P.p := hOutFull.2.1
                  have hnnzMax : nnz.toNat + 1 < 2 ^ 51 := by omega
                  have hm4 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
                        ps.pGroupKind, ps.pGroupW] ⋆
                      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                      array64 ps.pHi pb.hiWs ⋆ grpMem ⋆ array64 betaPtr betaWs ⋆
                      array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R) m3 := by
                    rw [hRl3Def] at hm3; exact sep_cast hm3 (by ac_rfl)
                  clear hm3
                  have hQ_ninf : Q (0xFFF0000000000000#64, ()) m3 :=
                    hRetNInf rWs3 aWs3 m3 hrL3 haL3 hm4
                  -- Join after `if (nnz > 0ULL)` receiving `(coeff_hi, eta_term_hi)`
                  refine wp_join_same_eb (ts := [f64, f64])
                    (fun xs => PrimalRumpCoeffs nnz.toNat xs.1 xs.2.1)
                    (fun Jc hJc => ?_) (fun _ (coeff_hi, eta_term_hi, ()) hCoeffs => ?_)
                  · -- Entry: compute `coeff_hi`, `eta_term_hi` when `nnz > 0ULL`
                    sym =>
                      fsteps_nogrp
                      · fcall hMulHi; rename_i ku_hi hkuHi
                        fcall hMulHi; rename_i two_ku_hi h2kuHi
                        fcall hSubLo; rename_i denom_lo hdenLo
                        fsteps_nogrp
                        fstep
                        ftactic =>
                          have hNonfinC : J () m3 := by
                            apply hJ () m3
                            sym => fsteps; tactic => exact hQ_ninf
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            fcall hDivHi; rename_i coeff_hi hcoeffHi
                            fsteps_nogrp
                            fcall hMulHi; rename_i eta_term_hi hetaHi
                            fsteps
                            tactic =>
                              have hdenF : f64IsFinite denom_lo = true :=
                                (f64IsFinite_iff_expMask denom_lo).mpr (by assumption)
                              have hdenPos : 0 < f64ValRat denom_lo :=
                                (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
                              obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
                              obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
                              obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
                              have hnnz1Eq : (nnz + 1).toNat = nnz.toNat + 1 :=
                                bv64_add1_toNat nnz (by omega)
                              have hkfExact := uitofp64_exact_lt_2_53 (nnz.toNat + 1) (by omega)
                              have hnnzExact := uitofp64_exact_lt_2_53 nnz.toNat (by omega)
                              change f64ValRat denom_lo ≤
                                f64ValRat 0x3FF0000000000000#64 - f64ValRat two_ku_hi at hdenLe
                              change f64ValRat 0x4000000000000000#64 * f64ValRat ku_hi ≤
                                f64ValRat two_ku_hi at h2kuLe
                              rw [f64ValRat_one] at hdenLe
                              rw [f64ValRat_two] at h2kuLe
                              change f64ValRat (f64OfInt ((nnz + 1).toNat : Int)) *
                                f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat ku_hi at hkuLe
                              rw [hnnz1Eq, hkfExact.2, f64ValRat_u64] at hkuLe
                              intro _
                              refine ⟨ku_hi, two_ku_hi, denom_lo, hdenPos, hkuLe, h2kuLe, hdenLe,
                                fun hcF => (hcoeffHi hcF).2.2.2, fun heF => ?_⟩
                              have heLe := (hetaHi heF).2.2
                              change f64ValRat (f64OfInt (nnz.toNat : Int)) *
                                f64ValRat 1#64 ≤ f64ValRat eta_term_hi at heLe
                              rw [hnnzExact.2, f64ValRat_ivEta] at heLe
                              exact heLe
                      · tactic =>
                          have h0n : (0 : BitVec 64).toNat = 0 := rfl
                          have hnnz0 : nnz.toNat = 0 := by omega
                          intro h; exact absurd h (by omega)
                  -- Loop 4: `while (i < n)` accumulating `r2_lo`
                  peel_blocks
                  refine wp_loop_inv_same (ts := [i64, f64])
                    (fun (i4, r2_lo, ()) => i4.toNat ≤ P.n ∧ f64IsFinite r2_lo = true ∧
                      f64ValRat r2_lo ≤ rangeSum 0 i4.toNat (fun k => ratSq (P.res β k)))
                    (fun (i4, _, ()) => P.n - i4.toNat)
                    (fun J4 hJ4 => ?_) (fun J4 (i4, r2_lo, ()) hinv4 ih4 => ?_)
                  · sym =>
                      fsteps
                      tactic =>
                        refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_⟩
                        change f64ValRat 0#64 ≤ rangeSum 0 0 _
                        rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
                  rcases hinv4 with ⟨hi4Le, hr2F, hr2Inv⟩
                  sym =>
                    fsteps_nogrp
                    · -- Loop 4 body: `!iv_is_finite(ri) || !iv_is_finite(ai)`
                      fstep
                      ftactic =>
                        have hi4Lt : i4.toNat < P.n := by omega
                        have hNonfinJ : J () m3 := by
                          apply hJ () m3
                          sym => fsteps; tactic => exact hQ_ninf
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hriF : f64IsFinite (rWs3[i4.toNat]'(by omega)) = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            have haiF : f64IsFinite (aWs3[i4.toNat]'(by omega)) = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            have hgr : rWs3[i4.toNat]'(by omega) = rWs3.getD i4.toNat 0#64 :=
                              getElem_eq_getD rWs3 0#64 (by omega) rfl
                            have hga : aWs3[i4.toNat]'(by omega) = aWs3.getD i4.toNat 0#64 :=
                              getElem_eq_getD aWs3 0#64 (by omega) rfl
                            have hRowI := primalResRowState_at_full hOutFull ⟨i4.toNat, hi4Lt⟩
                            rw [← hgr, ← hga] at hRowI
                            -- Join `r_abs_lo` after `if (nnz > 0ULL)`
                            refine wp_join_same_eb (ts := [f64])
                              (fun xs => f64IsFinite xs.1 = true ∧
                                (0 ≤ f64ValRat xs.1 →
                                  ratSq (f64ValRat xs.1) ≤ ratSq (P.res β ⟨i4.toNat, hi4Lt⟩)))
                              (fun Jr hJr => ?_)
                              (fun _ (rAbsLo, ()) ⟨hrAbsF, hrAbsBd⟩ => ?_)
                            · sym =>
                                fsteps_nogrp
                                · fcall hMulHi; rename_i ca hca
                                  fcall hAddHi; rename_i errI herrI
                                  fsteps_nogrp
                                  · fcall hSubLo; rename_i rAbsLo hrAbsLo
                                    fsteps
                                    · tactic =>
                                        have h0n : (0 : BitVec 64).toNat = 0 := rfl
                                        have hnnzPos : 1 ≤ nnz.toNat := by omega
                                        have hrAbsF : f64IsFinite rAbsLo = true :=
                                          (f64IsFinite_iff_expMask rAbsLo).mpr (by assumption)
                                        exact ⟨hrAbsF, primalFitRow_rump_lower_step hnnzPos hnnzMax
                                          hRowI hCoeffs hriF haiF hca herrI hrAbsLo hrAbsF⟩
                                    · tactic => exact hQ_ninf
                                  · tactic => exact hQ_ninf
                                · tactic =>
                                    have h0n : (0 : BitVec 64).toNat = 0 := rfl
                                    have hnnz0 : nnz.toNat = 0 := by omega
                                    have hEq0 := primalResRowState_zero_eq (hnnz0 ▸ hRowI) hriF haiF
                                    refine ⟨by rwa [f64IsFinite_fabs], fun _ => ?_⟩
                                    dsimp only [ivAbsMask] at hEq0
                                    rw [hEq0.2.2]; exact Rat.le_refl
                            -- Join `r2_lo'` after `if (r_abs_lo > 0.0)`
                            peel_blocks
                            let P_r2 (r2' : BitVec 64) : Prop :=
                              f64IsFinite r2' = true ∧
                              f64ValRat r2' ≤
                                rangeSum 0 (i4.toNat + 1) (fun k => ratSq (P.res β k))
                            have hSkipR2 : P_r2 r2_lo :=
                              ⟨hr2F, primalFit_acc_skip_step hi4Lt hr2Inv⟩
                            refine wp_join_same_eb (ts := [f64]) (fun xs => P_r2 xs.1)
                              (fun Jr2 hJr2 => ?_) (fun _ (r2', ()) hr2' => ?_)
                            · sym =>
                                fsteps_nogrp
                                fcall hMulLo; rename_i sqLo hsqLo
                                ftactic =>
                                  have hrAbsPos : 0 < f64ValRat rAbsLo :=
                                    (fcmpLeaf_gt_zero_iff hrAbsF).mp (by assumption)
                                  refine wp_join_same_eb (ts := [f64]) (fun xs => P_r2 xs.1)
                                    (fun _ hJt1 => ?_)
                                    (fun _ (x, ()) hx => by peel_blocks; exact hJr2 (x, ()) hx)
                                  sym =>
                                    fsteps_nogrp
                                    fcall hAddLo; rename_i r2New hr2New
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hr2NewF : f64IsFinite r2New = true :=
                                          (f64IsFinite_iff_expMask r2New).mpr (by assumption)
                                        refine wp_join_same_eb (ts := [f64])
                                          (fun xs => P_r2 xs.1) (fun _ hJt2 => ?_)
                                          (fun _ (x, ()) hx => by
                                            peel_blocks; exact hJt1 (x, ()) hx)
                                        sym =>
                                          fsteps
                                          · tactic =>
                                              exact ⟨f64IsFinite_zero, primalFit_acc_zero_step⟩
                                          · tactic =>
                                              exact ⟨hr2NewF, primalFit_acc_lower_step hi4Lt
                                                hr2Inv hrAbsBd hrAbsPos hsqLo hr2New hr2NewF⟩
                                    · tactic => exact hQ_ninf
                            sym =>
                              fsteps
                              · tactic => exact (bv64_measure_sub1 hi4Lt hPnLt64).2.2
                              · tactic =>
                                  obtain ⟨hi1, hi1Le, _⟩ := bv64_measure_sub1 hi4Lt hPnLt64
                                  exact ⟨hi1Le, hr2'.1, hi1.symm ▸ hr2'.2⟩
                    -- Exit Loop 4 (`i4 = P.n`): `fit_lo = f64_mul_lo(0.5, r2_lo)`
                    fcall hMulLo; rename_i fit_lo hfitLo
                    fsteps_nogrp
                    · ftactic =>
                        have hi4Not : ¬i4.toNat < P.n := hPn ▸ (by assumption)
                        have hi4Eq : i4.toNat = P.n := nat_eq_of_le_not_lt hi4Le hi4Not
                        rw [hi4Eq] at hr2Inv
                        have hfitF0 : f64IsFinite fit_lo = true :=
                          (f64IsFinite_iff_expMask fit_lo).mpr (by assumption)
                        -- Join `fit_lo'` after `if (fit_lo < 0.0) fit_lo = 0.0`
                        refine wp_join_same_eb (ts := [f64])
                          (fun xs => f64IsFinite xs.1 = true ∧
                            f64ValRat xs.1 ≤ (1 / 2) * normSq (P.res β))
                          (fun Jf hJf => ?_) (fun _ (fit_lo', ()) ⟨_, hFitBd⟩ => ?_)
                        · sym =>
                            fsteps
                            · tactic => exact ⟨f64IsFinite_zero, primalFit_lower_zero⟩
                            · tactic => exact ⟨hfitF0, primalFit_lower_finish hr2Inv hfitLo hfitF0⟩
                        -- Join for `ng = bwen_eff_n_groups(prob)`
                        peel_blocks
                        refine wp_join_same_eb (ts := [i64])
                          (fun xs => xs.1.toNat = P.effNg)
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
                                  beq_false_of_ne fun h =>
                                    hne (BitVec.eq_of_toNat_eq (hPng.trans h))
                                simp only [hPne, Bool.false_eq_true, ↓reduceIte]
                                exact hPng
                        -- Loop 5: `while (g < ng)` over blocks
                        peel_blocks
                        dsimp only at hngEq
                        refine wp_loop_inv_same (ts := [i64, f64, i64])
                          (fun (_, reg_lo, g, ()) => g.toNat ≤ P.effNg ∧
                            f64IsFinite reg_lo = true ∧
                            ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ →
                              f64ValRat reg_lo ≤
                                finSum (fun k : Fin P.effNg =>
                                  if k.val < g.toNat then P.blockPen k β (sβ k) else 0))
                          (fun (_, _, g, ()) => P.effNg - g.toNat)
                          (fun J5 hJ5 => ?_) (fun J5 (j5, reg_lo, g, ()) hinv5 ih5 => ?_)
                        · sym =>
                            fsteps
                            tactic =>
                              refine ⟨Nat.zero_le _, f64IsFinite_zero, fun sβ _ => ?_⟩
                              change f64ValRat 0#64 ≤ finSum (fun k : Fin P.effNg =>
                                if k.val < 0 then P.blockPen k β (sβ k) else 0)
                              rw [f64ValRat_zero,
                                finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp),
                                finSum_zero]
                              exact Rat.le_refl
                        rcases hinv5 with ⟨hgLe, hregLoF, hregInv⟩
                        sym =>
                          fsteps_nogrp
                          · -- Loop 5 body (`g < ng`): 4 group getters + Loop 5a + block penalty
                            ftactic =>
                              have hgLt : g.toNat < P.effNg := by
                                unfold UnifiedProb.effNg; rw [← hngEq]; assumption
                              let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
                              have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
                              have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
                              have hngPosIff : ps.nGroups ≠ 0#64 → 0 < P.ng := fun hne => by
                                have : ps.nGroups.toNat ≠ 0 :=
                                  fun h => hne (BitVec.eq_of_toNat_eq h)
                                omega
                              have hng0Iff : ps.nGroups = 0#64 → P.ng = 0 := fun h0 => by
                                rw [← hPng, h0]; rfl
                              have hEffLt : ps.nGroups ≠ 0#64 → g.toNat < P.ng := fun hne => by
                                have hPngPos := hngPosIff hne
                                have h := hgLt; unfold UnifiedProb.effNg at h
                                have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
                                simp only [hneB, Bool.false_eq_true, ↓reduceIte] at h; exact h
                              -- Getter 1: `g0 = bwen_grp_start(prob, g)`
                              refine wp_join_same_eb (ts := [i64])
                                (fun xs => xs.1.toNat = P.g0 gF)
                                (fun Jg0 hJg0 => ?_) (fun _ (g0, ()) hg0Eq => ?_)
                              · by_cases hng0 : ps.nGroups = 0#64
                                · sym =>
                                    fsteps
                                    tactic =>
                                      have hP0 := hng0Iff hng0
                                      have hg0Val : gF.val = 0 := by
                                        have := gF.isLt; unfold UnifiedProb.effNg at this
                                        simp only [hP0, beq_self_eq_true, ↓reduceIte] at this
                                        omega
                                      have hEq0 : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
                                        Fin.ext (by simp [hg0Val])
                                      unfold UnifiedProb.g0; rw [hEq0, (hGzero hP0).1]; rfl
                                · have hPngPos := hngPosIff hng0
                                  have ⟨hgpL, _, _⟩ := hgL hPngPos
                                  have hgLtNg := hEffLt hng0
                                  have hm4g := hm4; clear hm4; dsimp only [grpMem] at hm4g
                                  simp only [hng0, ↓reduceIte] at hm4g
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rw [setWidth64_toNat_32,
                                        getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat)
                                          (j := g.toNat) (by omega) rfl]
                                      exact (hGpos hPngPos).1 gF.castSucc
                              -- Getter 2: `g1 = bwen_grp_end(prob, g)`
                              peel_blocks
                              dsimp only at hg0Eq
                              refine wp_join_same_eb (ts := [i64])
                                (fun xs => xs.1.toNat = P.g1 gF)
                                (fun Jg1 hJg1 => ?_) (fun _ (g1, ()) hg1Eq => ?_)
                              · by_cases hng0 : ps.nGroups = 0#64
                                · sym =>
                                    fsteps
                                    tactic =>
                                      have hP0 := hng0Iff hng0
                                      have hg0Val : gF.val = 0 := by
                                        have := gF.isLt; unfold UnifiedProb.effNg at this
                                        simp only [hP0, beq_self_eq_true, ↓reduceIte] at this
                                        omega
                                      have hEqS : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                                        apply Fin.ext; unfold UnifiedProb.effNg
                                        simp only [Fin.val_succ, hg0Val, hP0, beq_self_eq_true,
                                          ↓reduceIte]
                                      unfold UnifiedProb.g1; rw [hEqS, (hGzero hP0).2.1, hPp]
                                · have hPngPos := hngPosIff hng0
                                  have ⟨hgpL, _, _⟩ := hgL hPngPos
                                  have hgLtNg := hEffLt hng0
                                  have hm4g := hm4; clear hm4; dsimp only [grpMem] at hm4g
                                  simp only [hng0, ↓reduceIte] at hm4g
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rw [setWidth64_toNat_32,
                                        getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat + 1)
                                          (j := g.toNat + 1) (by omega) rfl]
                                      exact (hGpos hPngPos).1 gF.succ
                              -- Getter 3: `kd = bwen_grp_kind(prob, g)`
                              peel_blocks
                              dsimp only at hg1Eq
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
                                  have hm4g := hm4; clear hm4; dsimp only [grpMem] at hm4g
                                  simp only [hng0, ↓reduceIte] at hm4g
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rw [getElem_eq_getD pb.gKindWs 0#32 (i := g.toNat)
                                        (j := g.toNat) (by omega) rfl]
                                      exact ((hGpos hPngPos).2 gF).1
                              -- Getter 4: `gw = bwen_grp_weight(prob, g)`
                              peel_blocks
                              dsimp only at hkdDec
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
                                  have hm4g := hm4; clear hm4; dsimp only [grpMem] at hm4g
                                  simp only [hng0, ↓reduceIte] at hm4g
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rw [getElem_eq_getD pb.gWws 0#64 (i := g.toNat)
                                        (j := g.toNat) (by omega) rfl]
                                      exact ⟨((hGpos hPngPos).2 gF).2.1, ((hGpos hPngPos).2 gF).2.2⟩
                              -- Loop 5a: `while (j < g1)` accumulating coordinate + group norms
                              peel_blocks
                              dsimp only at hgwF hgwV
                              refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
                                (fun (j5a, regC, l1Lo, l2sqLo, ()) =>
                                  P.g0 gF ≤ j5a.toNat ∧ j5a.toNat ≤ P.g1 gF ∧
                                  f64IsFinite regC = true ∧
                                  f64ValRat regC ≤
                                    f64ValRat reg_lo +
                                      rangeSum (P.g0 gF) j5a.toNat (fun c => P.penCoord c (β c)) ∧
                                  (f64IsFinite l1Lo = true ∧ 0 ≤ f64ValRat l1Lo ∧
                                    f64ValRat l1Lo ≤
                                      rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs)) ∧
                                  (f64IsFinite l2sqLo = true ∧ 0 ≤ f64ValRat l2sqLo ∧
                                    f64ValRat l2sqLo ≤
                                      rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c))))
                                (fun (j5a, _, _, _, ()) => P.g1 gF - j5a.toNat)
                                (fun J5a hJ5a => ?_)
                                (fun J5a (j5a, regC, l1Lo, l2sqLo, ()) hinv5a ih5a => ?_)
                              · sym =>
                                  fsteps
                                  tactic =>
                                    refine ⟨by omega, by omega, hregLoF,
                                      by rw [hg0Eq, rangeSum_empty]; grind, ?_, ?_⟩
                                    · refine ⟨f64IsFinite_zero, ?_, ?_⟩
                                      · change 0 ≤ f64ValRat 0#64
                                        rw [f64ValRat_zero]; exact Rat.le_refl
                                      · change f64ValRat 0#64 ≤ rangeSum (P.g0 gF) g0.toNat _
                                        rw [hg0Eq, rangeSum_empty, f64ValRat_zero]
                                        exact Rat.le_refl
                                    · refine ⟨f64IsFinite_zero, ?_, ?_⟩
                                      · change 0 ≤ f64ValRat 0#64
                                        rw [f64ValRat_zero]; exact Rat.le_refl
                                      · change f64ValRat 0#64 ≤ rangeSum (P.g0 gF) g0.toNat _
                                        rw [hg0Eq, rangeSum_empty, f64ValRat_zero]
                                        exact Rat.le_refl
                              rcases hinv5a with ⟨hj5aGe, hj5aLe, hregCF, hregC, hl1C, hl2C⟩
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
                                    have hbjF : f64IsFinite
                                        (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) = true := by
                                      rw [hgb]; exact hBetaFin cF
                                    have hbjV : f64ValRat
                                        (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) = β cF := by
                                      rw [hgb]
                                    have hC_j := hC cF
                                    let P_reg1 (reg1 : BitVec 64) : Prop :=
                                      f64IsFinite reg1 = true →
                                        f64ValRat reg1 ≤ f64ValRat regC +
                                          (P.lamPos cF * ratPosPart (β cF) +
                                            P.lamNeg cF * ratNegPart (β cF))
                                    have hReg1Skip : P_reg1 regC := primalCoordL1_lower_skip cF
                                    -- Join A: `lam_pos` / `lam_neg`
                                    refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
                                      (fun Jr1 hJr1 => ?_) (fun _ (reg1, ()) hreg1 => ?_)
                                    · refine wp_join0_same_eb True
                                        (fun Je1 hJe1 => ?_) (fun _ _ => ?_)
                                      · sym =>
                                          fsteps_nogrp
                                          · fcall hMulLo; rename_i prod hprod
                                            ftactic =>
                                              refine wp_join_same_eb (ts := [f64])
                                                (fun xs => P_reg1 xs.1) (fun _ hJt => ?_)
                                                (fun _ (x, ()) hx => by
                                                  peel_blocks; exact hJr1 (x, ()) hx)
                                              sym =>
                                                fsteps_nogrp
                                                · fcall hAddLo; rename_i reg1 hadd1
                                                  fsteps
                                                  tactic =>
                                                    have hlpV : f64ValRat
                                                        (pb.lpWs[j5a.toNat]'(hlpL.symm ▸ hj5aP)) =
                                                        P.lamPos cF := by
                                                      rw [getElem_eq_getD pb.lpWs 0#64
                                                        (hlpL.symm ▸ hj5aP) rfl]
                                                      exact hC_j.2.1
                                                    have hbPos : 0 < f64ValRat
                                                        (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) :=
                                                      (fcmpLeaf_gt_zero_iff hbjF).mp (by assumption)
                                                    exact primalCoordL1_lower_pos cF hbPos hbjV
                                                      hlpV hprod hadd1
                                                · tactic => exact hReg1Skip
                                                · tactic => exact hReg1Skip
                                          · tactic => trivial
                                          · tactic => trivial
                                      peel_blocks
                                      refine wp_join_same_eb (ts := [f64])
                                        (fun xs => P_reg1 xs.1) (fun Jr1' hJr1' => ?_)
                                        (fun _ (x, ()) hx => by
                                          peel_blocks; exact hJr1 (x, ()) hx)
                                      sym =>
                                        fsteps_nogrp
                                        · fcall hMulLo; rename_i prod hprod
                                          ftactic =>
                                            refine wp_join_same_eb (ts := [f64])
                                              (fun xs => P_reg1 xs.1) (fun _ hJt => ?_)
                                              (fun _ (x, ()) hx => by
                                                peel_blocks; exact hJr1' (x, ()) hx)
                                            sym =>
                                              fsteps_nogrp
                                              · fcall hAddLo; rename_i reg1 hadd1
                                                fsteps
                                                tactic =>
                                                  have hlnV : f64ValRat
                                                      (pb.lnWs[j5a.toNat]'(hlnL.symm ▸ hj5aP)) =
                                                      P.lamNeg cF := by
                                                    rw [getElem_eq_getD pb.lnWs 0#64
                                                      (hlnL.symm ▸ hj5aP) rfl]
                                                    exact hC_j.2.2.2.1
                                                  have hbNeg : f64ValRat
                                                      (betaWs[j5a.toNat]'(hbetaL.symm ▸ hj5aP)) <
                                                      0 :=
                                                    (fcmpLeaf_lt_zero_iff hbjF).mp (by assumption)
                                                  exact primalCoordL1_lower_neg cF hbNeg hbjV
                                                    hlnV hprod hadd1
                                              · tactic => exact hReg1Skip
                                              · tactic => exact hReg1Skip
                                        · tactic => exact hReg1Skip
                                        · tactic => exact hReg1Skip
                                    -- Join B: `rho[j] > 0.0 && bj != 0.0`
                                    peel_blocks
                                    let P_reg2 (reg2 : BitVec 64) : Prop :=
                                      f64IsFinite reg2 = true → f64IsFinite reg1 = true ∧
                                        f64ValRat reg2 ≤
                                          f64ValRat reg1 + (P.rho cF / 2) * ratSq (β cF)
                                    have hReg2Skip : P_reg2 reg1 := primalCoordRho_lower_skip cF
                                    refine wp_join_same_eb (ts := [f64])
                                      (fun xs => P_reg2 xs.1)
                                      (fun Jr2 hJr2 => ?_) (fun _ (reg2, ()) hreg2 => ?_)
                                    · sym =>
                                        fsteps_nogrp
                                        · fcall hMulLo; rename_i b2 hb2
                                          ftactic =>
                                            refine wp_join_same_eb (ts := [f64])
                                              (fun xs => P_reg2 xs.1) (fun _ hJt1 => ?_)
                                              (fun _ (x, ()) hx => by
                                                peel_blocks; exact hJr2 (x, ()) hx)
                                            sym =>
                                              fsteps_nogrp
                                              · fcall hMulLo; rename_i rb2 hrb2
                                                ftactic =>
                                                  refine wp_join_same_eb (ts := [f64])
                                                    (fun xs => P_reg2 xs.1) (fun _ hJt2 => ?_)
                                                    (fun _ (x, ()) hx => by
                                                      peel_blocks; exact hJt1 (x, ()) hx)
                                                  sym =>
                                                    fsteps_nogrp
                                                    · fcall hMulLo; rename_i halfRb2 hhalfRb2
                                                      ftactic =>
                                                        refine wp_join_same_eb (ts := [f64])
                                                          (fun xs => P_reg2 xs.1)
                                                          (fun _ hJt3 => ?_)
                                                          (fun _ (x, ()) hx => by
                                                            peel_blocks; exact hJt2 (x, ()) hx)
                                                        sym =>
                                                          fsteps_nogrp
                                                          · fcall hAddLo; rename_i reg2 hadd2
                                                            fsteps
                                                            tactic =>
                                                              have hrhoV : f64ValRat
                                                                  (pb.rhoWs[j5a.toNat]'(by omega)) =
                                                                  P.rho cF := by
                                                                rw [getElem_eq_getD pb.rhoWs 0#64
                                                                  (by omega) rfl]
                                                                exact hC_j.2.2.2.2.2.1
                                                              exact primalCoordRho_lower_pos cF
                                                                hbjV hrhoV hb2 hrb2 hhalfRb2 hadd2
                                                          · tactic => exact hReg2Skip
                                                          · tactic => exact hReg2Skip
                                                    · tactic => exact hReg2Skip
                                                    · tactic => exact hReg2Skip
                                              · tactic => exact hReg2Skip
                                              · tactic => exact hReg2Skip
                                        · tactic => exact hReg2Skip
                                        · tactic => exact hReg2Skip
                                    -- Join C: `l1_lo` / `l2sq_lo`
                                    peel_blocks
                                    dsimp only at hreg2
                                    let P_l1 (l1' : BitVec 64) : Prop :=
                                      f64IsFinite l1' = true ∧ 0 ≤ f64ValRat l1' ∧
                                      f64ValRat l1' ≤
                                        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs)
                                    let P_l2 (l2' : BitVec 64) : Prop :=
                                      f64IsFinite l2' = true ∧ 0 ≤ f64ValRat l2' ∧
                                      f64ValRat l2' ≤
                                        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c))
                                    have hl1Skip : P_l1 l1Lo :=
                                      primalL1_lower_skip_step hj5aGe hj5aP hl1C
                                    have hl2Skip : P_l2 l2sqLo :=
                                      primalL2_lower_skip_step hj5aGe hj5aP hl2C
                                    refine wp_join_same_eb (ts := [f64, f64])
                                      (fun xs => P_l1 xs.1 ∧ P_l2 xs.2.1)
                                      (fun Jc hJc => ?_) (fun _ (l1', l2sq', ()) ⟨hl1', hl2'⟩ => ?_)
                                    · refine wp_join0_same_eb True
                                        (fun Je2 hJe2 => ?_) (fun _ _ => ?_)
                                      · sym =>
                                          fsteps_nogrp
                                          · fcall hAddLo; rename_i nl1 hnl1
                                            ftactic =>
                                              refine wp_join_same_eb (ts := [f64])
                                                (fun xs => P_l1 xs.1) (fun _ hJt => ?_)
                                                (fun _ (x, ()) hx => by
                                                  peel_blocks
                                                  exact hJc (x, l2sqLo, ()) ⟨hx, hl2Skip⟩)
                                              sym =>
                                                fsteps
                                                tactic =>
                                                  have hnl1F : f64IsFinite nl1 = true :=
                                                    (f64IsFinite_iff_expMask nl1).mpr
                                                      (by assumption)
                                                  have hnl1Pos : 0 < f64ValRat nl1 :=
                                                    (fcmpLeaf_gt_zero_iff hnl1F).mp
                                                      (by assumption)
                                                  exact primalL1_lower_acc_step hj5aGe hj5aP hbjV
                                                    hl1C.2.2 hnl1 hnl1F hnl1Pos
                                          · tactic => trivial
                                          · tactic => trivial
                                      peel_blocks
                                      refine wp_join_same_eb (ts := [f64])
                                        (fun xs => P_l2 xs.1) (fun Jc' hJc' => ?_)
                                        (fun _ (x, ()) hx => by
                                          peel_blocks
                                          exact hJc (l1Lo, x, ()) ⟨hl1Skip, hx⟩)
                                      sym =>
                                        fsteps_nogrp
                                        fcall hMulLo; rename_i b2 hb2
                                        ftactic =>
                                          refine wp_join_same_eb (ts := [f64])
                                            (fun xs => P_l2 xs.1) (fun _ hJt1 => ?_)
                                            (fun _ (x, ()) hx => by
                                              peel_blocks; exact hJc' (x, ()) hx)
                                          sym =>
                                            fsteps_nogrp
                                            fcall hAddLo; rename_i nl2 hnl2
                                            ftactic =>
                                              refine wp_join_same_eb (ts := [f64])
                                                (fun xs => P_l2 xs.1) (fun _ hJt2 => ?_)
                                                (fun _ (x, ()) hx => by
                                                  peel_blocks; exact hJt1 (x, ()) hx)
                                              sym =>
                                                fsteps
                                                tactic =>
                                                  have hnl2F : f64IsFinite nl2 = true :=
                                                    (f64IsFinite_iff_expMask nl2).mpr
                                                      (by assumption)
                                                  have hnl2Pos : 0 < f64ValRat nl2 :=
                                                    (fcmpLeaf_gt_zero_iff hnl2F).mp
                                                      (by assumption)
                                                  exact primalL2_lower_acc_step hj5aGe hj5aP
                                                    hbjV hl2C.2.2 hb2 hnl2 hnl2F hnl2Pos
                                    -- Check `iv_is_finite(reg2)` and re-enter Loop 5a
                                    sym =>
                                      fsteps
                                      · tactic =>
                                          exact (bv64_measure_sub1 hj5aLt
                                            (Nat.lt_of_le_of_lt hg1p hPpLt64)).2.2
                                      · tactic =>
                                          have h2F : f64IsFinite reg2 = true :=
                                            (f64IsFinite_iff_expMask reg2).mpr (by assumption)
                                          obtain ⟨h1, h1Le, _⟩ := bv64_measure_sub1 hj5aLt
                                            (Nat.lt_of_le_of_lt hg1p hPpLt64)
                                          exact ⟨h1.symm ▸ Nat.le_succ_of_le hj5aGe, h1Le, h2F,
                                            h1.symm ▸ primalLoop5a_lower_step hj5aGe hj5aP hregC
                                              hreg1 hreg2 h2F,
                                            h1.symm ▸ hl1', h1.symm ▸ hl2'⟩
                                      · tactic => exact hQ_ninf
                                -- Exit Loop 5a (`j5a = g1`): group penalty!
                                ftactic =>
                                  have hj5aNot : ¬j5a.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
                                  have hj5aEq : j5a.toNat = P.g1 gF :=
                                    nat_eq_of_le_not_lt hj5aLe hj5aNot
                                  rw [hj5aEq] at hregC hl1C hl2C
                                  have ⟨hElIff, hSglIff, _⟩ := bwen_gkind_decode_cases hkdDec
                                  let P_blk (regAfter : BitVec 64) : Prop :=
                                    f64IsFinite regAfter = true →
                                      ∀ s_g : Rat, 0 ≤ s_g →
                                        rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
                                          ratSq s_g →
                                        f64ValRat regAfter ≤ f64ValRat reg_lo + P.blockPen gF β s_g
                                  have hBlkSkip : P_blk regC :=
                                    primalGroupBlock_lower_skip gF hregC
                                  refine wp_join_same_eb (ts := [f64])
                                    (fun xs => P_blk xs.1)
                                    (fun Jb hJb => ?_) (fun _ (regAfter, ()) hBlk => ?_)
                                  · refine wp_join0_same_eb True
                                      (fun Je hJe => ?_) (fun _ _ => ?_)
                                    · sym =>
                                        fsteps_nogrp
                                        · fcall hMulLo; rename_i l1Sq hl1Sq
                                          ftactic =>
                                            refine wp_join_same_eb (ts := [f64])
                                              (fun xs => P_blk xs.1) (fun _ hJt1 => ?_)
                                              (fun _ (x, ()) hx => by
                                                peel_blocks; exact hJb (x, ()) hx)
                                            sym =>
                                              fsteps_nogrp
                                              · fcall hMulLo; rename_i gwL1Sq hgwL1Sq
                                                ftactic =>
                                                  refine wp_join_same_eb (ts := [f64])
                                                    (fun xs => P_blk xs.1) (fun _ hJt2 => ?_)
                                                    (fun _ (x, ()) hx => by
                                                      peel_blocks; exact hJt1 (x, ()) hx)
                                                  sym =>
                                                    fsteps_nogrp
                                                    · fcall hMulLo; rename_i halfGw hhalfGw
                                                      ftactic =>
                                                        refine wp_join_same_eb (ts := [f64])
                                                          (fun xs => P_blk xs.1)
                                                          (fun _ hJt3 => ?_)
                                                          (fun _ (x, ()) hx => by
                                                            peel_blocks; exact hJt2 (x, ()) hx)
                                                        sym =>
                                                          fsteps_nogrp
                                                          · fcall hAddLo; rename_i regAfter haddA
                                                            fsteps
                                                            tactic =>
                                                              have hkd1 : kd = 1#32 := by assumption
                                                              exact primalGroupBlock_lower_elitist
                                                                gF (hElIff.mp hkd1) hgwV hregC
                                                                hl1C.2.1 hl1C.2.2 hl1Sq hgwL1Sq
                                                                hhalfGw haddA
                                                          · tactic => exact hBlkSkip
                                                          · tactic => exact hBlkSkip
                                                    · tactic => exact hBlkSkip
                                                    · tactic => exact hBlkSkip
                                              · tactic => exact hBlkSkip
                                              · tactic => exact hBlkSkip
                                        · tactic => trivial
                                        · tactic => trivial
                                        · tactic => trivial
                                    peel_blocks
                                    refine wp_join_same_eb (ts := [f64])
                                      (fun xs => P_blk xs.1) (fun Jb' hJb' => ?_)
                                      (fun _ (x, ()) hx => by
                                        peel_blocks; exact hJb (x, ()) hx)
                                    sym =>
                                      fsteps_nogrp
                                      · fcall hSqrtLo; rename_i sqBit hsqBit
                                        ftactic =>
                                          refine wp_join_same_eb (ts := [f64])
                                            (fun xs => P_blk xs.1) (fun _ hJt1 => ?_)
                                            (fun _ (x, ()) hx => by
                                              peel_blocks; exact hJb' (x, ()) hx)
                                          sym =>
                                            fsteps_nogrp
                                            · fcall hMulLo; rename_i gwSq hgwSq
                                              ftactic =>
                                                refine wp_join_same_eb (ts := [f64])
                                                  (fun xs => P_blk xs.1) (fun _ hJt2 => ?_)
                                                  (fun _ (x, ()) hx => by
                                                    peel_blocks; exact hJt1 (x, ()) hx)
                                                sym =>
                                                  fsteps_nogrp
                                                  · fcall hAddLo; rename_i regAfter haddA
                                                    fsteps
                                                    tactic =>
                                                      have hkd2 : kd = 2#32 := by assumption
                                                      exact primalGroupBlock_lower_sgl gF
                                                        (hSglIff.mp hkd2) hgwV hregC hl2C.2.2
                                                        hsqBit hgwSq haddA
                                                  · tactic => exact hBlkSkip
                                                  · tactic => exact hBlkSkip
                                            · tactic => exact hBlkSkip
                                            · tactic => exact hBlkSkip
                                      · tactic => exact hBlkSkip
                                      · tactic => exact hBlkSkip
                                      · tactic => exact hBlkSkip
                                  -- Check `iv_is_finite(regAfter)` and re-enter Loop 5
                                  sym =>
                                    fsteps
                                    · tactic => exact (bv64_measure_sub1 hgLt hEffLt64).2.2
                                    · tactic =>
                                        have hAF : f64IsFinite regAfter = true :=
                                          (f64IsFinite_iff_expMask regAfter).mpr (by assumption)
                                        obtain ⟨hg1, hg1Le, _⟩ := bv64_measure_sub1 hgLt hEffLt64
                                        exact ⟨hg1Le, hAF,
                                          hg1.symm ▸ primalLoop5_lower_step hgLt hregInv (hBlk hAF)⟩
                                    · tactic => exact hQ_ninf
                          -- Exit Loop 5 (`g = ng`): `P_lo = f64_add_lo(fit_lo', reg_lo)`
                          fcall hAddLo; rename_i pLo hpLo
                          fsteps
                          · tactic =>
                              have hpLoF : f64IsFinite pLo = true :=
                                (f64IsFinite_iff_expMask pLo).mpr (by assumption)
                              have hgNot : ¬g.toNat < P.effNg := by
                                unfold UnifiedProb.effNg; rw [← hngEq]; assumption
                              have hgEq : g.toNat = P.effNg := nat_eq_of_le_not_lt hgLe hgNot
                              rw [hgEq] at hregInv
                              exact hRetFin rWs3 aWs3 pLo _ hrL3 haL3 (by framecalc)
                                ⟨hBetaFin, hBoxFeas,
                                  primalFinal_lower_obj hFitBd hregInv hpLo hpLoF⟩
                          · tactic => exact hQ_ninf
                    · tactic => exact hQ_ninf

#assert_std3 bwen_vsolv_primal_lower_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.PrimalLower
