/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafDualMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.RelaxedComplete
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafDualWp`: WP Proof for `bwen_l0_vsolv_leaf_dual_lower`

Verifies function 9 of `bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`) against
`bwenL0VsolvLeafDualLowerSpec` via `c0_subexpr!` (`ldlLoopSub`):
1. Unconditional soundness: `ok = true → L0NodeDualCert P lam0 (decodeAssign P.p assignBs) θ D_lo`.
2. Completeness & tightness under `L0CompleteRegime` at any leaf with `|θ| ≤ l0LeafMrHat Rg`:
   `ok = true ∧ |D_lo| ≤ pow2Z 1018 ∧ Pl0.nodeDualObj a θ - l0LeafDualFpErr Rg M_lam0 ≤ D_lo`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafDualWp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafDualMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Memory Layout, Pure Soundness, & Bitvector Helpers (`<= std3`) -/

private def LdlExpMem (probPtr lam0Ptr assignPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws thetaWs : List (BitVec 64))
    (assignBs : List (BitVec 8)) (outS : BwenCertOutStruct)
    (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
    array64 thetaPtr thetaWs ⋆
    array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
      outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
    Rrest

private theorem ldl_mem_equiv (probPtr lam0Ptr assignPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws thetaWs : List (BitVec 64))
    (assignBs : List (BitVec 8)) (R : Mem 64 → Prop) :
    ∃ Rrest : Mem 64 → Prop, ∀ (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      LdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps pb lam0Ws thetaWs assignBs
        outS Rrest m0 := by
  refine ⟨(if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆ R, fun outS m0 => ?_⟩
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
    BwenCertOutStruct.toWords LdlExpMem
  constructor <;> exact fun h => sep_cast h (by ac_rfl)

private def LdlReg (P : UnifiedProb) (lam0 : RVec P.p)
    (assignBs : List (BitVec 8)) (thetaWs : List (BitVec 64)) : Prop :=
  ∃ (_hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    ((L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      ∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec) ∨
     (L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      ∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed0)) ∧
    ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg

private theorem ldl_rangeSum_zero {k : Nat} (f : Fin k → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun q => by simp), finSum_zero]

private theorem ldl_rangeSum_full {k : Nat} (f : Fin k → Rat) : rangeSum 0 k f = finSum f := by
  unfold rangeSum
  exact finSum_congr fun q => by
    have : 0 ≤ q.val ∧ q.val < k := ⟨Nat.zero_le _, q.isLt⟩; simp [this]

private theorem ldl_xtVec_eq_rangeSum {P : UnifiedProb} (θ : RVec P.n) (j : Fin P.p) :
    rangeSum 0 P.n (fun i => P.X i j * θ i) = P.xtVec θ j := by
  rw [ldl_rangeSum_full]; rfl

private theorem ldl_coord_conj_sound {P : UnifiedProb} {θ : RVec P.n} (j : Fin P.p)
    {vLo vHi lpW lnW rhoW loW hiW rCp rCn psiP psiN : BitVec 64}
    (hvLoLe : f64ValRat vLo ≤ P.xtVec θ j) (hvHiGe : P.xtVec θ j ≤ f64ValRat vHi)
    (hlpEq : f64ValRat lpW = P.lamPos j) (hlnEq : f64ValRat lnW = P.lamNeg j)
    (hrhoEq : f64ValRat rhoW = P.rho j)
    (hloD : decodeLoBound loW = some (P.lo j)) (hhiD : decodeHiBound hiW = some (P.hi j))
    (hloF : f64IsFinite loW = true) (hhiF : f64IsFinite hiW = true)
    (hcpGe : f64ValRat vHi - f64ValRat lpW ≤ f64ValRat (ivNextUp rCp))
    (hcnGe : f64ValRat (vLo ^^^ 0x8000000000000000#64) - f64ValRat lnW ≤ f64ValRat (ivNextUp rCn))
    (hPsiP : ∀ c x : Rat, c ≤ f64ValRat (ivNextUp rCp) → 0 ≤ x → x ≤ f64ValRat hiW →
      c * x - (f64ValRat rhoW / 2) * ratSq x ≤ f64ValRat psiP)
    (hPsiN : ∀ c x : Rat, c ≤ f64ValRat (ivNextUp rCn) → 0 ≤ x →
      x ≤ f64ValRat (loW ^^^ 0x8000000000000000#64) →
      c * x - (f64ValRat rhoW / 2) * ratSq x ≤ f64ValRat psiN)
    (hpF : f64IsFinite psiP = true) (hnF : f64IsFinite psiN = true) :
    let cj := if fcmpLeaf .gt .d psiP psiN then psiP else psiN
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      P.xtVec θ j * z ≤ P.penCoord j z + f64ValRat cj := by
  intro cj z hzLo hzHi
  have hloEq : P.lo j = some (f64ValRat loW) := by
    unfold decodeLoBound at hloD; simp only [hloF, ↓reduceIte, Option.some.injEq] at hloD
    exact hloD.symm
  have hhiEq : P.hi j = some (f64ValRat hiW) := by
    unfold decodeHiBound at hhiD; simp only [hhiF, ↓reduceIte, Option.some.injEq] at hhiD
    exact hhiD.symm
  rw [hloEq] at hzLo; rw [hhiEq] at hzHi
  unfold loSat at hzLo; unfold hiSat at hzHi
  have hcjGeP : f64ValRat psiP ≤ f64ValRat cj := by
    dsimp only [cj]; split
    · exact Rat.le_refl
    · rename_i hngt
      exact Classical.byContradiction fun hlt => by
        exact hngt ((fcmpLeaf_eq_rat_gt hpF hnF).mpr (by grind))
  have hcjGeN : f64ValRat psiN ≤ f64ValRat cj := by
    dsimp only [cj]; split
    · rename_i hgt; exact Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hpF hnF).mp hgt)
    · exact Rat.le_refl
  unfold UnifiedProb.penCoord ratPosPart ratNegPart
  by_cases hz : 0 ≤ z
  · have h1 := hPsiP (P.xtVec θ j - P.lamPos j) z (by rw [hlpEq] at hcpGe; grind) hz hzHi
    rw [hrhoEq] at h1
    have hpos : (if 0 ≤ z then z else 0) = z := ite_eq_left hz
    have hneg : (if z ≤ 0 then -z else 0) = 0 := by split <;> grind
    rw [hpos, hneg]; grind
  · have h1 := hPsiN (-P.xtVec θ j - P.lamNeg j) (-z)
      (by rw [f64ValRat_neg, hlnEq] at hcnGe; grind)
      (by grind) (by rw [f64ValRat_neg]; grind)
    rw [hrhoEq] at h1
    have hsq : ratSq (-z) = ratSq z := by unfold ratSq; grind
    rw [hsq] at h1
    have hpos : (if 0 ≤ z then z else 0) = 0 := ite_eq_right hz
    have hneg : (if z ≤ 0 then -z else 0) = -z := ite_eq_left (by grind)
    rw [hpos, hneg]; grind

private theorem decodeLo_finite_of_some {loW : BitVec 64} {v : Rat}
    (h : decodeLoBound loW = some (some v)) : f64IsFinite loW = true ∧ f64ValRat loW = v := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite loW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h

private theorem decodeHi_finite_of_some {hiW : BitVec 64} {v : Rat}
    (h : decodeHiBound hiW = some (some v)) : f64IsFinite hiW = true ∧ f64ValRat hiW = v := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite hiW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h

private theorem ldl_yt_prod_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (i : Fin P.n) :
    (P.y i * θ i).abs ≤ (P.n : Rat) * R.M_y * l0LeafMrHat R := by
  have hmrhNN := l0LeafMrHat_nonneg R
  have h1 : (P.y i * θ i).abs ≤ R.M_y * l0LeafMrHat R := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθ i)
  have hn1 : (1 : Rat) ≤ (P.n : Rat) := Rat.natCast_le_natCast.mpr R.hDims.1
  have h2 := Rat.mul_le_mul_of_nonneg_right hn1 (Rat.mul_nonneg R.hMy hmrhNN)
  grind

private theorem ldl_yt_partial_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (k : Nat) :
    (rangeSum 0 k (fun i => P.y i * θ i)).abs ≤ (P.n : Rat) * R.M_y * l0LeafMrHat R := by
  have hmrhNN := l0LeafMrHat_nonneg R
  have h1 := finSum_abs_le (fun i : Fin P.n => if 0 ≤ i.val ∧ i.val < k then P.y i * θ i else 0)
  have h2 : finSum (fun i : Fin P.n =>
      (if 0 ≤ i.val ∧ i.val < k then P.y i * θ i else 0).abs) ≤
      finSum (fun _ : Fin P.n => R.M_y * l0LeafMrHat R) := by
    refine finSum_le fun i => ?_
    by_cases hk : 0 ≤ i.val ∧ i.val < k
    · simp only [hk.1, hk.2, and_self, ↓reduceIte, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθ i)
    · simp only [hk, ↓reduceIte]
      have : (0 : Rat).abs = 0 := by decide
      rw [this]; exact Rat.mul_nonneg R.hMy hmrhNN
  rw [finSum_const] at h2; exact Rat.le_trans h1 (by grind)

private theorem ldl_tt_prod_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (i : Fin P.n) :
    (θ i * θ i).abs ≤ (P.n : Rat) * ratSq (l0LeafMrHat R) := by
  have h1 : (θ i * θ i).abs ≤ ratSq (l0LeafMrHat R) := by
    rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hθ i) (hθ i)
  have hn1 : (1 : Rat) ≤ (P.n : Rat) := Rat.natCast_le_natCast.mpr R.hDims.1
  have h2 := Rat.mul_le_mul_of_nonneg_right hn1 (ratSq_nonneg (l0LeafMrHat R))
  grind

private theorem ldl_tt_partial_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (k : Nat) :
    (rangeSum 0 k (fun i => ratSq (θ i))).abs ≤ (P.n : Rat) * ratSq (l0LeafMrHat R) := by
  have hnn : 0 ≤ rangeSum 0 k (fun i => ratSq (θ i)) :=
    finSum_nonneg fun i => by split; exact ratSq_nonneg _; exact Rat.le_refl
  rw [rat_abs_eq, ite_eq_left hnn]
  have h1 : rangeSum 0 k (fun i => ratSq (θ i)) ≤
      finSum (fun _ : Fin P.n => ratSq (l0LeafMrHat R)) := by
    unfold rangeSum; refine finSum_le fun i => ?_
    split
    · dsimp only
      rw [show ratSq (θ i) = (θ i).abs * (θ i).abs by
        unfold ratSq; rw [rat_abs_eq]; split <;> grind]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hθ i) (hθ i)
    · exact ratSq_nonneg _
  rw [finSum_const] at h1; exact h1

private theorem ldl_xt_prod_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (i : Fin P.n) (j : Fin P.p) :
    (P.X i j * θ i).abs ≤ (P.n : Rat) * R.M_X * l0LeafMrHat R := by
  have hmrhNN := l0LeafMrHat_nonneg R
  have h1 : (P.X i j * θ i).abs ≤ R.M_X * l0LeafMrHat R := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hθ i)
  have hn1 : (1 : Rat) ≤ (P.n : Rat) := Rat.natCast_le_natCast.mpr R.hDims.1
  have h2 := Rat.mul_le_mul_of_nonneg_right hn1 (Rat.mul_nonneg R.hMX hmrhNN)
  grind

private theorem ldl_xt_partial_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (j : Fin P.p) (k : Nat) :
    (rangeSum 0 k (fun i => P.X i j * θ i)).abs ≤ (P.n : Rat) * R.M_X * l0LeafMrHat R := by
  have hmrhNN := l0LeafMrHat_nonneg R
  have h1 := finSum_abs_le (fun i : Fin P.n => if 0 ≤ i.val ∧ i.val < k then P.X i j * θ i else 0)
  have h2 : finSum (fun i : Fin P.n =>
      (if 0 ≤ i.val ∧ i.val < k then P.X i j * θ i else 0).abs) ≤
      finSum (fun _ : Fin P.n => R.M_X * l0LeafMrHat R) := by
    refine finSum_le fun i => ?_
    by_cases hk : 0 ≤ i.val ∧ i.val < k
    · simp only [hk.1, hk.2, and_self, ↓reduceIte, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hθ i)
    · simp only [hk, ↓reduceIte]
      have : (0 : Rat).abs = 0 := by decide
      rw [this]; exact Rat.mul_nonneg R.hMX hmrhNN
  rw [finSum_const] at h2; exact Rat.le_trans h1 (by grind)

private theorem ldl_xt_step_tight {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0Val : L0ValidProb P lam0)
    (_hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    {θ : RVec P.n} (hθB : ∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg)
    {i : Nat} (hiLt : i < P.n) (jFin : Fin P.p)
    {vLo vHi xW tW rPv rVLo rVHi : BitVec 64}
    (hvLoF : f64IsFinite vLo = true) (hvHiF : f64IsFinite vHi = true)
    (hxF : f64IsFinite xW = true) (htF : f64IsFinite tW = true)
    (hxV : f64ValRat xW = P.X ⟨i, hiLt⟩ jFin) (htV : f64ValRat tW = θ ⟨i, hiLt⟩)
    (hrPv : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d tW)) rPv)
    (hrVLo : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d vLo) (unpackFloat .d (ivNextDn rPv))) rVLo)
    (hrVHi : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d vHi) (unpackFloat .d (ivNextUp rPv))) rVHi)
    (hTLo : rangeSum 0 i (fun k => P.X k jFin * θ k) -
      (i : Rat) * (20 * u64 * ((P.n : Rat) * Rg.M_X * l0LeafMrHat Rg) + 20 * eta64) ≤
      f64ValRat vLo)
    (hvLoU : f64ValRat vLo ≤ rangeSum 0 i (fun k => P.X k jFin * θ k))
    (hvHiL : rangeSum 0 i (fun k => P.X k jFin * θ k) ≤ f64ValRat vHi)
    (hTHi : f64ValRat vHi ≤ rangeSum 0 i (fun k => P.X k jFin * θ k) +
      (i : Rat) * (20 * u64 * ((P.n : Rat) * Rg.M_X * l0LeafMrHat Rg) + 20 * eta64)) :
    f64IsFinite (ivNextDn rPv) = true ∧ f64IsFinite (ivNextUp rPv) = true ∧
    f64IsFinite (ivNextDn rVLo) = true ∧ f64IsFinite (ivNextUp rVHi) = true ∧
    rangeSum 0 (i + 1) (fun k => P.X k jFin * θ k) -
      ((i + 1 : Nat) : Rat) * (20 * u64 * ((P.n : Rat) * Rg.M_X * l0LeafMrHat Rg) + 20 * eta64) ≤
      f64ValRat (ivNextDn rVLo) ∧
    f64ValRat (ivNextUp rVHi) ≤ rangeSum 0 (i + 1) (fun k => P.X k jFin * θ k) +
      ((i + 1 : Nat) : Rat) *
        (20 * u64 * ((P.n : Rat) * Rg.M_X * l0LeafMrHat Rg) + 20 * eta64) := by
  have hBds := l0_regime_pow2_bounds Rg hL0Val.2.2.1
  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := by
    rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr Rg.hDims.2.1
  have hMvNN : 0 ≤ (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) (l0LeafMrHat_nonneg Rg)
  have hMv634 : (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg ≤ pow2Z 634 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMX hnLe20 Rg.hNoOverflow.1 (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) (l0LeafMrHat_nonneg Rg)
      h1 hBds.2.2.2.1 (c := 634) (by omega)
  have hstep := rangeSum_step (Nat.zero_le _) hiLt (fun k => P.X k jFin * θ k)
  have hS := iv_signed_pair_step hvLoF hvHiF hxF htF hrPv hrVLo hrVHi hiLt P.hn.2 hMvNN
    (Rat.le_trans hMv634 (pow2Z_le_of_le (by omega)))
    (by rw [hxV, htV]; exact ldl_xt_prod_abs (R := Rg) hθB ⟨i, hiLt⟩ jFin)
    (by rw [hxV, htV, ← hstep]; exact ldl_xt_partial_abs (R := Rg) hθB jFin (i + 1))
    hTLo hvLoU hvHiL hTHi
  rw [hstep, ← hxV, ← htV]
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.2.2⟩

private theorem ldl_fixed1_psi_tight {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0Val : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    {θ : RVec P.n} (hθB : ∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg) (jFin : Fin P.p)
    {vLo vHi lpW lnW rhoW loW hiW rCp rCn psiP psiN : BitVec 64}
    (hvLoF : f64IsFinite vLo = true) (hvHiF : f64IsFinite vHi = true)
    (hlpF : f64IsFinite lpW = true) (hlpV : f64ValRat lpW = P.lamPos jFin)
    (hlnF : f64IsFinite lnW = true) (hlnV : f64ValRat lnW = P.lamNeg jFin)
    (hrhoF : f64IsFinite rhoW = true) (hrhoV : f64ValRat rhoW = P.rho jFin)
    (hloF : f64IsFinite loW = true) (hhiF : f64IsFinite hiW = true)
    (hloD : decodeLoBound loW = some (P.lo jFin)) (hhiD : decodeHiBound hiW = some (P.hi jFin))
    (hTLo : P.xtVec θ jFin - l0LeafDualDotErr Rg ≤ f64ValRat vLo)
    (hvLoU : f64ValRat vLo ≤ P.xtVec θ jFin) (hvHiL : P.xtVec θ jFin ≤ f64ValRat vHi)
    (hTHi : f64ValRat vHi ≤ P.xtVec θ jFin + l0LeafDualDotErr Rg)
    (hrCp : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d vHi) (unpackFloat .d lpW)) rCp)
    (hrCn : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (vLo ^^^ 0x8000000000000000#64)) (unpackFloat .d lnW)) rCn)
    (hPsiP2 : ∀ (ρMin M_ρ M_β M_bar : Rat),
      f64IsFinite (ivNextUp rCp) = true → f64IsFinite rhoW = true → f64IsFinite hiW = true →
      0 < ρMin → pow2Z (-200) ≤ ρMin → ρMin ≤ f64ValRat rhoW → f64ValRat rhoW ≤ M_ρ →
      M_ρ ≤ pow2Z 200 → 0 ≤ f64ValRat hiW → f64ValRat hiW ≤ M_β → M_β ≤ pow2Z 200 →
      (f64ValRat (ivNextUp rCp)).abs ≤ M_bar → M_bar ≤ pow2Z 645 →
      let M_rb := M_ρ * M_β
      let bdyErr := ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * ρMin)
      let M_lin := M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β
      let endErr := 32 * u64 * M_lin + (32 + 4 * M_ρ) * eta64
      let M_int := ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / ρMin
      let intErr := 32 * u64 * M_int + (32 + 4 / ρMin) * eta64
      f64IsFinite psiP = true ∧ 0 ≤ f64ValRat psiP ∧
      f64ValRat psiP ≤
        l0HalfConjExact (f64ValRat (ivNextUp rCp)) (f64ValRat rhoW) (f64ValRat hiW) +
          bdyErr + endErr + intErr)
    (hPsiN2 : ∀ (ρMin M_ρ M_β M_bar : Rat),
      f64IsFinite (ivNextUp rCn) = true → f64IsFinite rhoW = true →
      f64IsFinite (loW ^^^ 0x8000000000000000#64) = true →
      0 < ρMin → pow2Z (-200) ≤ ρMin → ρMin ≤ f64ValRat rhoW → f64ValRat rhoW ≤ M_ρ →
      M_ρ ≤ pow2Z 200 → 0 ≤ f64ValRat (loW ^^^ 0x8000000000000000#64) →
      f64ValRat (loW ^^^ 0x8000000000000000#64) ≤ M_β → M_β ≤ pow2Z 200 →
      (f64ValRat (ivNextUp rCn)).abs ≤ M_bar → M_bar ≤ pow2Z 645 →
      let M_rb := M_ρ * M_β
      let bdyErr := ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * ρMin)
      let M_lin := M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β
      let endErr := 32 * u64 * M_lin + (32 + 4 * M_ρ) * eta64
      let M_int := ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / ρMin
      let intErr := 32 * u64 * M_int + (32 + 4 / ρMin) * eta64
      f64IsFinite psiN = true ∧ 0 ≤ f64ValRat psiN ∧
      f64ValRat psiN ≤ l0HalfConjExact (f64ValRat (ivNextUp rCn)) (f64ValRat rhoW)
        (f64ValRat (loW ^^^ 0x8000000000000000#64)) +
        bdyErr + endErr + intErr) :
    let cjW := if fcmpLeaf .gt .d psiP psiN then psiP else psiN
    f64IsFinite psiP = true ∧ f64IsFinite psiN = true ∧ f64IsFinite cjW = true ∧
    0 ≤ f64ValRat cjW ∧
    f64ValRat cjW ≤ (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord jFin (P.xtVec θ jFin) +
      l0LeafHalfConjErr Rg := by
  intro cjW
  have hBar := leaf_dual_barc_prep hL0Val hReg hθB jFin
    hvLoF hvHiF hlpF hlpV hlnF hlnV hTLo hvLoU hvHiL hTHi hrCp hrCn
  have hlo0 : loVal jFin ≤ 0 := by have h := (hL0Val.2.2.2 jFin).1; rw [hlo jFin] at h; exact h
  have hhi0 : 0 ≤ hiVal jFin := by have h := (hL0Val.2.2.2 jFin).2.1; rw [hhi jFin] at h; exact h
  have hloEq := decodeLo_finite_of_some (by rw [hloD, hlo jFin])
  have hhiEq := decodeHi_finite_of_some (by rw [hhiD, hhi jFin])
  have hloB : (loVal jFin).abs ≤ Rg.M_β := (Rg.hbox jFin).1
  have hhiB : (hiVal jFin).abs ≤ Rg.M_β := (Rg.hbox jFin).2
  have hρPos : 0 < Rg.ρMin := hReg.1
  have hρ200 : pow2Z (-200) ≤ Rg.ρMin := hReg.2.1 ▸ Rg.hNoOverflow.2.2.2.2.2.1
  have hρLo : Rg.ρMin ≤ f64ValRat rhoW := by rw [hrhoV]; exact Rg.hrhoLo jFin
  have hρHi : f64ValRat rhoW ≤ Rg.M_ρ := by rw [hrhoV]; exact Rg.hrhoHi jFin
  have hhiLeMβ : f64ValRat hiW ≤ Rg.M_β := by rw [hhiEq.2]; exact (rat_abs_le_iff.mp hhiB).2
  have hloLeMβ : f64ValRat (loW ^^^ 0x8000000000000000#64) ≤ Rg.M_β := by
    rw [f64ValRat_neg, hloEq.2]; have := (rat_abs_le_iff.mp hloB).1; grind
  have hPT := hPsiP2 Rg.ρMin Rg.M_ρ Rg.M_β _ hBar.2.1 hrhoF hhiF hρPos hρ200 hρLo hρHi
    Rg.hNoOverflow.2.2.2.2.1 (by rw [hhiEq.2]; exact hhi0) hhiLeMβ Rg.hNoOverflow.2.2.1
    hBar.2.2.2.1 hBar.1
  have hNT := hPsiN2 Rg.ρMin Rg.M_ρ Rg.M_β _ hBar.2.2.1 hrhoF (by rw [f64IsFinite_fneg]; exact hloF)
    hρPos hρ200 hρLo hρHi Rg.hNoOverflow.2.2.2.2.1 (by rw [f64ValRat_neg, hloEq.2]; grind)
    hloLeMβ Rg.hNoOverflow.2.2.1 hBar.2.2.2.2.1 hBar.1
  have hδbarNN : 0 ≤ l0LeafDualDotErr Rg +
      4 * u64 * ((P.n : Rat) * Rg.M_X * l0LeafMrHat Rg + l0LeafDualDotErr Rg + Rg.M_lam) +
      4 * eta64 := by
    have hMvNN := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) Rg.hMX)
      (l0LeafMrHat_nonneg Rg)
    have hδvNN : 0 ≤ l0LeafDualDotErr Rg := Rat.mul_nonneg Rat.natCast_nonneg
      (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMvNN
          have := eta64_pos; grind)
    have hsumNN : 0 ≤ (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg + l0LeafDualDotErr Rg + Rg.M_lam := by
      have := Rg.hMlam; grind
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hsumNN
    have := eta64_pos; grind
  have hρjPos : 0 < P.rho jFin := rat_lt_of_lt_of_le hρPos (Rg.hrhoLo jFin)
  have hLipP := l0HalfConjExact_mono_lip hρjPos hhi0 hδbarNN hBar.2.2.2.2.2.2.1
  have hLipN := l0HalfConjExact_mono_lip hρjPos (by grind : 0 ≤ -loVal jFin) hδbarNN
    hBar.2.2.2.2.2.2.2.2
  have hBConjEq :
      max (l0HalfConjExact (P.xtVec θ jFin - P.lamPos jFin) (P.rho jFin) (hiVal jFin))
          (l0HalfConjExact (-P.xtVec θ jFin - P.lamNeg jFin) (P.rho jFin) (-loVal jFin)) =
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord jFin (P.xtVec θ jFin) :=
    l0HalfConjExact_max_eq_conjCoord (P.toBwenProblem loVal hiVal hlo hhi hcurv) jFin
      (P.xtVec θ jFin) hρjPos hlo0 hhi0 (Rg.hlamNN jFin).1 (Rg.hlamNN jFin).2
  have hhiMul := Rat.mul_le_mul_of_nonneg_right
    (show hiVal jFin ≤ Rg.M_β by rw [← hhiEq.2]; exact hhiLeMβ) hδbarNN
  have hloMul := Rat.mul_le_mul_of_nonneg_right
    (show -loVal jFin ≤ Rg.M_β by have := (rat_abs_le_iff.mp hloB).1; grind) hδbarNN
  have hmaxDef : ∀ x y : Rat, max x y = if x ≤ y then y else x := fun _ _ => rfl
  have hmax1 : l0HalfConjExact (P.xtVec θ jFin - P.lamPos jFin) (P.rho jFin) (hiVal jFin) ≤
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord jFin (P.xtVec θ jFin) := by
    rw [← hBConjEq, hmaxDef]; split <;> grind
  have hmax2 : l0HalfConjExact (-P.xtVec θ jFin - P.lamNeg jFin) (P.rho jFin) (-loVal jFin) ≤
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord jFin (P.xtVec θ jFin) := by
    rw [← hBConjEq, hmaxDef]; split <;> grind
  rw [hrhoV, hhiEq.2] at hPT; rw [hrhoV, f64ValRat_neg, hloEq.2] at hNT
  refine ⟨hPT.1, hNT.1, by dsimp only [cjW]; split; exact hPT.1; exact hNT.1,
    by dsimp only [cjW]; split; exact hPT.2.1; exact hNT.2.1, ?_⟩
  have hPbound : f64ValRat psiP ≤
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord jFin (P.xtVec θ jFin) +
        l0LeafHalfConjErr Rg := by
    have hp := hPT.2.2; unfold l0LeafHalfConjErr; dsimp only at hp ⊢; grind
  have hNbound : f64ValRat psiN ≤
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord jFin (P.xtVec θ jFin) +
        l0LeafHalfConjErr Rg := by
    have hn := hNT.2.2; unfold l0LeafHalfConjErr; dsimp only at hn ⊢; grind
  dsimp only [cjW]; split; exact hPbound; exact hNbound

private theorem ldl_fixed1_fl_step_tight {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0Val : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    {a : Fin P.p → NodeState} {j : Nat} (hjLt : j < P.p) (ha1 : a ⟨j, hjLt⟩ = .fixed1)
    {flLo l0W rFl : BitVec 64} (hflF : f64IsFinite flLo = true) (hl0F : f64IsFinite l0W = true)
    (hl0V : f64ValRat l0W = lam0 ⟨j, hjLt⟩)
    (hrFl : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d flLo) (unpackFloat .d l0W)) rFl)
    (hFlPrev : rangeSum 0 j (fun k => if a k = .fixed1 then lam0 k else 0) -
      (j : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hflU : f64ValRat flLo ≤ rangeSum 0 j (fun k => if a k = .fixed1 then lam0 k else 0)) :
    f64IsFinite (ivNextDn rFl) = true ∧
    rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then lam0 k else 0) -
      ((j + 1 : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) ≤
      f64ValRat (ivNextDn rFl) := by
  have hflStep := rangeSum_step (Nat.zero_le _) hjLt (fun k => if a k = .fixed1 then lam0 k else 0)
  have hp12 : (P.p : Rat) ≤ pow2Z 12 := by
    rw [pow2Z_12_eq]; exact Rat.natCast_le_natCast.mpr hL0Val.2.2.1
  have hS := iv_nonneg_sum_dn_step hflF hl0F hrFl hjLt P.hp.2
    (Rat.mul_nonneg Rat.natCast_nonneg hReg.2.2.1)
    (Rat.le_trans (pow2Z_mul_le Rat.natCast_nonneg hReg.2.2.1 hp12 hReg.2.2.2.1 (c := 212)
      (by omega)) (pow2Z_le_of_le (by omega)))
    (finSum_nonneg fun k => by
      dsimp only; split; · split; exact (hL0Val.2.2.2 k).2.2; exact Rat.le_refl
      · exact Rat.le_refl)
    (hL0Val.2.2.2 ⟨j, hjLt⟩).2.2
    (by
      have h1 : rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then lam0 k else 0) ≤
          finSum (fun _ : Fin P.p => M_lam0) := by
        unfold rangeSum; refine finSum_le fun k => ?_
        dsimp only; split; · split; exact hReg.2.2.2.2 k; exact hReg.2.2.1
        · exact hReg.2.2.1
      rw [finSum_const] at h1; rw [hflStep] at h1
      simp only [ha1, ↓reduceIte] at h1; exact h1)
    hFlPrev hflU hl0V
  refine ⟨hS.1, ?_⟩
  rw [hflStep]; simp only [ha1, ↓reduceIte]; exact hS.2.1

private theorem ldl_fixed0_step {P : UnifiedProb} {lam0 : RVec P.p} {a : Fin P.p → NodeState}
    {θ : RVec P.n} {j : Nat} (hjLt : j < P.p) (_hL0Val : L0ValidProb P lam0)
    (ha0 : a ⟨j, hjLt⟩ = .fixed0) {flLo cjHi : BitVec 64} {C : Fin P.p → Rat}
    (hflF : f64IsFinite flLo = true) (hcjF : f64IsFinite cjHi = true)
    (hCSound : ∀ k : Fin P.p, k.val < j → a k = .fixed1 →
      ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → P.xtVec θ k * z ≤ P.penCoord k z + C k)
    (hflU : f64ValRat flLo ≤ rangeSum 0 j (fun k => if a k = .fixed1 then lam0 k else 0))
    (hcjL : rangeSum 0 j (fun k => if a k = .fixed1 then C k else 0) ≤ f64ValRat cjHi)
    (hTight : ∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
      (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat Rg) →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let M_l0s := (P.p : Rat) * M_lam0
      let M_v := (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg
      let M_cj1 := (M_v + l0LeafDualDotErr Rg + Rg.M_lam) * Rg.M_β +
        ratSq (Rg.M_ρ * Rg.M_β + 4 * u64 * Rg.M_ρ * Rg.M_β + 4 * eta64) / Rg.ρMin +
        l0LeafHalfConjErr Rg
      rangeSum 0 j (fun k => if a k = .fixed1 then lam0 k else 0) -
        (j : Rat) * (8 * u64 * M_l0s + 8 * eta64) ≤ f64ValRat flLo ∧
      0 ≤ f64ValRat cjHi ∧
      f64ValRat cjHi ≤
        rangeSum 0 j (fun k => if a k = .fixed1 then B.conjCoord k (P.xtVec θ k) else 0) +
          (j : Rat) * (l0LeafHalfConjErr Rg + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)) :
    f64IsFinite flLo = true ∧ f64IsFinite cjHi = true ∧ a ⟨j, hjLt⟩ ≠ .undec ∧
    (∃ C' : Fin P.p → Rat,
      (∀ k : Fin P.p, k.val < j + 1 → a k = .fixed1 →
        ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → P.xtVec θ k * z ≤ P.penCoord k z + C' k) ∧
      f64ValRat flLo ≤ rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then lam0 k else 0) ∧
      rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then C' k else 0) ≤ f64ValRat cjHi) ∧
    (∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
      (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat Rg) →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let M_l0s := (P.p : Rat) * M_lam0
      let M_v := (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg
      let M_cj1 := (M_v + l0LeafDualDotErr Rg + Rg.M_lam) * Rg.M_β +
        ratSq (Rg.M_ρ * Rg.M_β + 4 * u64 * Rg.M_ρ * Rg.M_β + 4 * eta64) / Rg.ρMin +
        l0LeafHalfConjErr Rg
      rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then lam0 k else 0) -
        ((j + 1 : Nat) : Rat) * (8 * u64 * M_l0s + 8 * eta64) ≤ f64ValRat flLo ∧
      0 ≤ f64ValRat cjHi ∧
      f64ValRat cjHi ≤
        rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then B.conjCoord k (P.xtVec θ k) else 0) +
          ((j + 1 : Nat) : Rat) *
            (l0LeafHalfConjErr Rg + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)) := by
  have hne1 : a ⟨j, hjLt⟩ ≠ .fixed1 := by rw [ha0]; intro h; cases h
  have hflStep : rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then lam0 k else 0) =
      rangeSum 0 j (fun k => if a k = .fixed1 then lam0 k else 0) := by
    rw [rangeSum_step (Nat.zero_le _) hjLt]; simp only [hne1, ↓reduceIte]; grind
  have hcjStep : rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then C k else 0) =
      rangeSum 0 j (fun k => if a k = .fixed1 then C k else 0) := by
    rw [rangeSum_step (Nat.zero_le _) hjLt]; simp only [hne1, ↓reduceIte]; grind
  refine ⟨hflF, hcjF, (by rw [ha0]; intro h; cases h),
    ⟨C, (fun k hk ha1k => by
      have hne : k.val ≠ j := fun h => by
        have : k = ⟨j, hjLt⟩ := Fin.ext h; subst this; rw [ha0] at ha1k; cases ha1k
      exact hCSound k (by omega) ha1k),
      (by rw [hflStep]; exact hflU), (by rw [hcjStep]; exact hcjL)⟩,
    fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB => ?_⟩
  have ⟨hFlP, hCjNN, hCjP⟩ := hTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
  have hcjStepNN : 0 ≤ l0LeafHalfConjErr Rg +
      8 * u64 * ((P.p : Rat) * ((↑P.n * Rg.M_X * l0LeafMrHat Rg +
        l0LeafDualDotErr Rg + Rg.M_lam) * Rg.M_β +
        ratSq (Rg.M_ρ * Rg.M_β + 4 * u64 * Rg.M_ρ * Rg.M_β + 4 * eta64) / Rg.ρMin +
        l0LeafHalfConjErr Rg)) + 8 * eta64 := by
    have h1 : 0 ≤ l0LeafHalfConjErr Rg := by
      unfold l0LeafHalfConjErr
      have hmrhNN := l0LeafMrHat_nonneg Rg
      have hMvNN := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) Rg.hMX) hmrhNN
      have hdvNN : 0 ≤ l0LeafDualDotErr Rg := by
        unfold l0LeafDualDotErr
        exact Rat.mul_nonneg Rat.natCast_nonneg
          (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos)) hMvNN)
            (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos)))
      have hdbNN : 0 ≤ l0LeafDualDotErr Rg +
          4 * u64 * ((P.n : Rat) * Rg.M_X * l0LeafMrHat Rg + l0LeafDualDotErr Rg + Rg.M_lam) +
          4 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
          (by have := Rg.hMlam; grind : 0 ≤ (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg +
            l0LeafDualDotErr Rg + Rg.M_lam)
        have := eta64_pos; grind
      have hlip := Rat.mul_nonneg Rg.hMβ hdbNN
      have hbdy := rat_div_nonneg
        (ratSq_nonneg (4 * u64 * (Rg.M_ρ * Rg.M_β) + 4 * eta64))
        (rat_mul_pos (by decide : (0 : Rat) < 2) hReg.1)
      have hlin : 0 ≤ (↑P.n * Rg.M_X * l0LeafMrHat Rg + l0LeafDualDotErr Rg + Rg.M_lam +
          (l0LeafDualDotErr Rg + 4 * u64 * (↑P.n * Rg.M_X * l0LeafMrHat Rg + l0LeafDualDotErr Rg +
            Rg.M_lam) + 4 * eta64)) * Rg.M_β + (1 / 2) * Rg.M_ρ * ratSq Rg.M_β := by
        have hs1 : 0 ≤ (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg + l0LeafDualDotErr Rg + Rg.M_lam +
            (l0LeafDualDotErr Rg + 4 * u64 * ((P.n : Rat) * Rg.M_X * l0LeafMrHat Rg +
              l0LeafDualDotErr Rg + Rg.M_lam) + 4 * eta64) := by
          have := Rg.hMlam; grind
        have ha := Rat.mul_nonneg hs1 Rg.hMβ
        have hb := Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 2) Rg.hMρ)
          (ratSq_nonneg Rg.M_β)
        grind
      have hend : 0 ≤ 32 * u64 * ((↑P.n * Rg.M_X * l0LeafMrHat Rg + l0LeafDualDotErr Rg +
            Rg.M_lam + (l0LeafDualDotErr Rg + 4 * u64 * (↑P.n * Rg.M_X * l0LeafMrHat Rg +
              l0LeafDualDotErr Rg + Rg.M_lam) + 4 * eta64)) * Rg.M_β +
            (1 / 2) * Rg.M_ρ * ratSq Rg.M_β) + (32 + 4 * Rg.M_ρ) * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hlin
        have := Rat.mul_nonneg (by have := Rg.hMρ; grind : 0 ≤ 32 + 4 * Rg.M_ρ)
          (Rat.le_of_lt eta64_pos)
        grind
      have hint1 := rat_div_nonneg
        (ratSq_nonneg (Rg.M_ρ * Rg.M_β + 4 * u64 * (Rg.M_ρ * Rg.M_β) + 4 * eta64)) hReg.1
      have hint : 0 ≤ 32 * u64 *
          (ratSq (Rg.M_ρ * Rg.M_β + 4 * u64 * (Rg.M_ρ * Rg.M_β) + 4 * eta64) / Rg.ρMin) +
          (32 + 4 / Rg.ρMin) * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hint1
        have := Rat.mul_nonneg
          (by have := rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hReg.1; grind :
            0 ≤ 32 + 4 / Rg.ρMin)
          (Rat.le_of_lt eta64_pos)
        grind
      dsimp only [UnifiedProb.toBwenProblem]
      exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg hlip hbdy) hend) hint
    have h2 : 0 ≤ (↑P.n * Rg.M_X * l0LeafMrHat Rg + l0LeafDualDotErr Rg + Rg.M_lam) * Rg.M_β +
        ratSq (Rg.M_ρ * Rg.M_β + 4 * u64 * Rg.M_ρ * Rg.M_β + 4 * eta64) / Rg.ρMin +
        l0LeafHalfConjErr Rg := by
      have hmrhNN := l0LeafMrHat_nonneg Rg
      have hMvNN := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) Rg.hMX) hmrhNN
      have hdvNN : 0 ≤ l0LeafDualDotErr Rg := by
        unfold l0LeafDualDotErr
        exact Rat.mul_nonneg Rat.natCast_nonneg
          (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos)) hMvNN)
            (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos)))
      have hs0 : 0 ≤ (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg + l0LeafDualDotErr Rg + Rg.M_lam :=
        Rat.add_nonneg (Rat.add_nonneg hMvNN hdvNN) Rg.hMlam
      have ha := Rat.mul_nonneg hs0 Rg.hMβ
      have hb := rat_div_nonneg
        (ratSq_nonneg (Rg.M_ρ * Rg.M_β + 4 * u64 * Rg.M_ρ * Rg.M_β + 4 * eta64)) hReg.1
      exact Rat.add_nonneg (Rat.add_nonneg ha hb) h1
    exact Rat.add_nonneg
      (Rat.add_nonneg h1
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) h2)))
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
  have hBStep : rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord k (P.xtVec θ k) else 0) =
      rangeSum 0 j (fun k => if a k = .fixed1 then
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord k (P.xtVec θ k) else 0) := by
    rw [rangeSum_step (Nat.zero_le _) hjLt]; simp only [hne1, ↓reduceIte]; grind
  have hl0NN : 0 ≤ 8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64 :=
    Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hReg.2.2.1))
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
  have hle1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_succ j)) hl0NN
  have hle2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_succ j)) hcjStepNN
  dsimp only; rw [hflStep, hBStep]
  have hSubL : ∀ {a b c d : Rat}, b ≤ c → a - b ≤ d → a - c ≤ d := fun _ _ => by grind
  have hAddL : ∀ {a b c d : Rat}, b ≤ c → d ≤ a + b → d ≤ a + c := fun _ _ => by grind
  exact ⟨hSubL hle1 hFlP, hCjNN, hAddL hle2 hCjP⟩

private theorem ldl_exit_cert {P : UnifiedProb} {lam0 : RVec P.p} {a : Fin P.p → NodeState}
    {θ : RVec P.n} {C : Fin P.p → Rat} {dfLo flLo cjHi rBase rD : BitVec 64}
    (hdfLe : f64ValRat dfLo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hflU : f64ValRat flLo ≤ finSum (fun k => if a k = .fixed1 then lam0 k else 0))
    (hcjL : finSum (fun k => if a k = .fixed1 then C k else 0) ≤ f64ValRat cjHi)
    (hbLe : f64ValRat (ivNextDn rBase) ≤ f64ValRat dfLo + f64ValRat flLo)
    (hdLe : f64ValRat (ivNextDn rD) ≤ f64ValRat (ivNextDn rBase) - f64ValRat cjHi)
    (hLeafAll : ∀ k : Fin P.p, a k ≠ .undec)
    (hCSound : ∀ k : Fin P.p, a k = .fixed1 →
      ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → P.xtVec θ k * z ≤ P.penCoord k z + C k) :
    L0NodeDualCert P lam0 a θ (f64ValRat (ivNextDn rD)) := by
  refine ⟨C, fun k hne0 => ?_, ?_⟩
  · cases hak : a k with
    | fixed0 => exact absurd hak hne0
    | fixed1 => exact hCSound k hak
    | undec => exact absurd hak (hLeafAll k)
  · refine Rat.le_trans
      (by grind : f64ValRat (ivNextDn rD) ≤
        dot P.y θ - (1 / 2) * normSq θ +
          finSum (fun k => if a k = .fixed1 then lam0 k else 0) -
          finSum (fun k => if a k = .fixed1 then C k else 0)) ?_
    have hEq := congrArg (dot P.y θ - (1 / 2) * normSq θ +
        finSum (fun k => if a k = .fixed1 then lam0 k else 0) - ·)
      (finSum_congr (n := P.p) (f := fun k => if a k = .fixed1 then C k else 0)
        (g := fun j => match a j with
          | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j)) fun k => by
        cases hak : a k with
        | fixed0 => simp
        | fixed1 => simp
        | undec => exact absurd hak (hLeafAll k))
    exact hEq ▸ Rat.le_refl

private def LdlLoop1Tight (P : UnifiedProb) (lam0 : RVec P.p) (θ : RVec P.n) (i : Nat)
    (ytLo ttHi : BitVec 64) : Prop :=
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg) →
    let M_yt := (P.n : Rat) * Rg.M_y * l0LeafMrHat Rg
    let M_tt := (P.n : Rat) * ratSq (l0LeafMrHat Rg)
    rangeSum 0 i (fun k => P.y k * θ k) -
      (i : Rat) * (20 * u64 * M_yt + 20 * eta64) ≤ f64ValRat ytLo ∧
    f64ValRat ttHi ≤ rangeSum 0 i (fun k => ratSq (θ k)) +
      (i : Rat) * (20 * u64 * M_tt + 20 * eta64)

private def LdlVTight (P : UnifiedProb) (lam0 : RVec P.p) (θ : RVec P.n) (jFin : Fin P.p)
    (i : Nat) (vLo vHi : BitVec 64) : Prop :=
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg) →
    let M_v := (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg
    rangeSum 0 i (fun k => P.X k jFin * θ k) -
      (i : Rat) * (20 * u64 * M_v + 20 * eta64) ≤ f64ValRat vLo ∧
    f64ValRat vHi ≤ rangeSum 0 i (fun k => P.X k jFin * θ k) +
      (i : Rat) * (20 * u64 * M_v + 20 * eta64)

private def LdlLoop2Tight (P : UnifiedProb) (lam0 : RVec P.p) (a : Fin P.p → NodeState)
    (θ : RVec P.n) (j : Nat) (flLo cjHi : BitVec 64) : Prop :=
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat Rg) →
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let M_l0s := (P.p : Rat) * M_lam0
    let M_v := (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg
    let M_cj1 := (M_v + l0LeafDualDotErr Rg + Rg.M_lam) * Rg.M_β +
      ratSq (Rg.M_ρ * Rg.M_β + 4 * u64 * Rg.M_ρ * Rg.M_β + 4 * eta64) / Rg.ρMin +
      l0LeafHalfConjErr Rg
    rangeSum 0 j (fun k => if a k = .fixed1 then lam0 k else 0) -
      (j : Rat) * (8 * u64 * M_l0s + 8 * eta64) ≤ f64ValRat flLo ∧
    0 ≤ f64ValRat cjHi ∧
    f64ValRat cjHi ≤
      rangeSum 0 j (fun k => if a k = .fixed1 then B.conjCoord k (P.xtVec θ k) else 0) +
        (j : Rat) * (l0LeafHalfConjErr Rg + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)

private def LdlStepPost (P : UnifiedProb) (lam0 : RVec P.p) (assignBs : List (BitVec 8))
    (thetaWs : List (BitVec 64)) (j : Nat) (hjLt : j < P.p) (flN cjN : BitVec 64) : Prop :=
  let a := decodeAssign P.p assignBs
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  f64IsFinite flN = true ∧ f64IsFinite cjN = true ∧ a ⟨j, hjLt⟩ ≠ .undec ∧
  (a ⟨j, hjLt⟩ = .fixed1 → 0 < P.rho ⟨j, hjLt⟩) ∧
  ((∀ k : Fin P.p, k.val < j + 1 → a k = .fixed0) → flN = 0#64 ∧ cjN = 0#64) ∧
  (∃ C' : Fin P.p → Rat,
    (∀ k : Fin P.p, k.val < j + 1 → a k = .fixed1 →
      ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
        P.xtVec θ k * z ≤ P.penCoord k z + C' k) ∧
    f64ValRat flN ≤ rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then lam0 k else 0) ∧
    rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then C' k else 0) ≤ f64ValRat cjN) ∧
  LdlLoop2Tight P lam0 a θ (j + 1) flN cjN

/-! ## 2. Structural Sub-AST (`c0_subexpr!`) for Phase 2 of `leaf_dual_lower` -/

private c0_subexpr! ldlLoopSub from bwen_l0_vsolv_leaf_dual_lower_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_call "f64_next_up", callSkip 1,
   to_call "f64_next_dn", callSkip 1, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT]

private c0_subexpr! ldlFixed1Sub from bwen_l0_vsolv_leaf_dual_lower_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_call "f64_next_up", callSkip 1,
   to_call "f64_next_dn", callSkip 1, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_group 1]

/-! ## 3. Phase 2a: `st == FIXED1` Coordinate Body (`ldl_fixed1_body_wp`) -/

set_option maxHeartbeats 400000 in
private theorem ldl_fixed1_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hHalfConj : Γ.Has "bwen_l0_vsolv_half_conj_hi" bwenL0VsolvHalfConjHiSpec)
    {probPtr lam0Ptr assignPtr thetaPtr outPtr nBV flLo cjHi j rhoW loW hiW : BitVec 64}
    {J : Cont [i64, f64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws thetaWs : List (BitVec 64)} {assignBs : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {Rrest : Mem 64 → Prop} {mem : Mem 64}
    {C : Fin P.p → Rat}
    (hnBV : nBV = ps.n) (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hthetaLen : thetaWs.length = P.n)
    (hlamVal : ∀ q : Fin P.p,
      f64IsFinite (lam0Ws.getD q.val 0#64) = true ∧ f64ValRat (lam0Ws.getD q.val 0#64) = lam0 q)
    (hThetaFin : ∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true)
    (hjLt : j.toNat < P.p) (ha1 : decodeAssign P.p assignBs ⟨j.toNat, hjLt⟩ = .fixed1)
    (hrhoW : rhoW = pb.rhoWs.getD j.toNat 0#64)
    (hloW : loW = pb.loWs.getD j.toNat 0#64)
    (hhiW : hiW = pb.hiWs.getD j.toNat 0#64)
    (hflF : f64IsFinite flLo = true) (hcjF : f64IsFinite cjHi = true)
    (hCSound : ∀ k : Fin P.p, k.val < j.toNat → decodeAssign P.p assignBs k = .fixed1 →
      ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
        P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k * z ≤ P.penCoord k z + C k)
    (hflU : f64ValRat flLo ≤
      rangeSum 0 j.toNat (fun k => if decodeAssign P.p assignBs k = .fixed1 then lam0 k else 0))
    (hcjL : rangeSum 0 j.toNat
      (fun k => if decodeAssign P.p assignBs k = .fixed1 then C k else 0) ≤ f64ValRat cjHi)
    (hTight : LdlLoop2Tight P lam0 (decodeAssign P.p assignBs)
      (fun i => f64ValRat (thetaWs.getD i.val 0#64)) j.toNat flLo cjHi)
    (hmExp : LdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps pb lam0Ws thetaWs
      assignBs out0 Rrest mem)
    (hRetErr : ∀ (e : BitVec 64) (m' : Mem 64),
      LdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps pb lam0Ws thetaWs assignBs
        { out0 with D_lo := ivNInfBits, errCode := e } Rrest m' →
      ¬LdlReg P lam0 assignBs thetaWs → Q (false, ()) m')
    (hJ2Step : ∀ (iN flN cjN : BitVec 64),
      LdlStepPost P lam0 assignBs thetaWs j.toNat hjLt flN cjN →
      J (iN, flN, cjN, ()) mem) :
    wp Γ Q X
      (ldlFixed1Sub probPtr lam0Ptr thetaPtr outPtr nBV flLo cjHi j (J, ()) rhoW loW hiW) mem := by
  subst hnBV; subst hrhoW; subst hloW; subst hhiW
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hxLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hlpLen : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnLen : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoordVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let a := decodeAssign P.p assignBs
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
  unfold LdlExpMem at hmExp
  unfold ldlFixed1Sub
  sym =>
    fsteps
    · -- Guard passed: `rho_j > 0 && finite(lo_j) && finite(hi_j)` -> inner dot loop `i = 0..n`
      ftactic =>
        have hlpE : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
          getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
        have hlnE : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
          getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
        have hl0E : lam0Ws[j.toNat]'(by omega) = lam0Ws.getD j.toNat 0#64 :=
          getElem_eq_getD lam0Ws 0#64 (by omega) rfl
        have hrhoF : f64IsFinite (pb.rhoWs.getD j.toNat 0#64) = true := (hCoordVal jFin).2.2.2.2.1
        have hrhoV : f64ValRat (pb.rhoWs.getD j.toNat 0#64) = P.rho jFin :=
          (hCoordVal jFin).2.2.2.2.2.1
        have hloF : f64IsFinite (pb.loWs.getD j.toNat 0#64) = true :=
          (f64IsFinite_iff_expMask _).mpr (by assumption)
        have hhiF : f64IsFinite (pb.hiWs.getD j.toNat 0#64) = true :=
          (f64IsFinite_iff_expMask _).mpr (by assumption)
        have hlpF : f64IsFinite (pb.lpWs[j.toNat]'(by omega)) = true := by
          rw [hlpE]; exact (hCoordVal jFin).1
        have hlpV : f64ValRat (pb.lpWs[j.toNat]'(by omega)) = P.lamPos jFin := by
          rw [hlpE]; exact (hCoordVal jFin).2.1
        have hlnF : f64IsFinite (pb.lnWs[j.toNat]'(by omega)) = true := by
          rw [hlnE]; exact (hCoordVal jFin).2.2.1
        have hlnV : f64ValRat (pb.lnWs[j.toNat]'(by omega)) = P.lamNeg jFin := by
          rw [hlnE]; exact (hCoordVal jFin).2.2.2.1
        have hl0F : f64IsFinite (lam0Ws[j.toNat]'(by omega)) = true := by
          rw [hl0E]; exact (hlamVal jFin).1
        have hl0V : f64ValRat (lam0Ws[j.toNat]'(by omega)) = lam0 jFin := by
          rw [hl0E]; exact (hlamVal jFin).2
        refine wp_loop_inv_same (ts := [i64, f64, f64])
          (fun (i, vLo, vHi, ()) => i.toNat ≤ P.n ∧
            f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
            f64ValRat vLo ≤ rangeSum 0 i.toNat (fun k => P.X k jFin * θ k) ∧
            rangeSum 0 i.toNat (fun k => P.X k jFin * θ k) ≤ f64ValRat vHi ∧
            LdlVTight P lam0 θ jFin i.toNat vLo vHi)
          (fun (i, _, _, ()) => P.n - i.toNat)
          (fun J2a hJ2a => ?_) (fun J2a (i, vLo, vHi, ()) hinv2a ih2a => ?_)
        · sym =>
            fsteps
            tactic =>
              have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
              have h0n : ((0 : BitVec 64)).toNat = 0 := rfl
              refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero,
                by rw [hz0, h0n, ldl_rangeSum_zero]; exact Rat.le_refl,
                by rw [hz0, h0n, ldl_rangeSum_zero]; exact Rat.le_refl,
                fun _ _ _ _ _ _ _ _ _ => ?_⟩
              rw [hz0, h0n, ldl_rangeSum_zero]
              intro M_v
              change 0 - 0 * (20 * u64 * M_v + 20 * eta64) ≤ 0 ∧
                0 ≤ 0 + 0 * (20 * u64 * M_v + 20 * eta64)
              rw [Rat.zero_mul, Rat.sub_self, Rat.add_zero]
              exact ⟨Rat.le_refl, Rat.le_refl⟩
        · rcases hinv2a with ⟨hiLe, hvLoF, hvHiF, hvLoU, hvHiL, hvTight⟩
          sym =>
            fsteps_nogrp
            · -- `i < n`: accumulate `v_lo, v_hi`
              ftactic =>
                have hiLt : i.toNat < P.n := by omega
                have hltIdx : i.toNat + j.toNat * ps.n.toNat < pb.xWs.length := by
                  rw [hPn, hxLen]
                  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
                  rw [Nat.succ_mul] at h1; rw [Nat.mul_comm P.n P.p]; omega
                let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
                have hxE : pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx =
                    pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 :=
                  getElem_eq_getD pb.xWs 0#64 hltIdx (by rw [hPn]; omega)
                have hxF : f64IsFinite
                    (pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx) = true := by
                  rw [hxE]; exact (hxVal iFin jFin).1
                have hxV : f64ValRat
                    (pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx) = P.X iFin jFin := by
                  rw [hxE]; exact (hxVal iFin jFin).2
                have htE : thetaWs[i.toNat]'(by omega) = thetaWs.getD i.toNat 0#64 :=
                  getElem_eq_getD thetaWs 0#64 (by omega) rfl
                have htF : f64IsFinite (thetaWs[i.toNat]'(by omega)) = true := by
                  rw [htE]; exact hThetaFin iFin
                have htV : f64ValRat (thetaWs[i.toNat]'(by omega)) = θ iFin := by rw [htE]
                sym =>
                  fsteps_nogrp
                  fcall hDn; fsteps_nogrp; fcall hUp; fsteps_nogrp
                  fcall hDn; fsteps_nogrp; fcall hUp; fsteps
                  · tactic =>
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      rw [hi1]; omega
                  · tactic =>
                      rename_i rPv hrPv rVLo hrVLo hrVHi hcpLo hcpHi hcvLo
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      have hpLoF : f64IsFinite (ivNextDn rPv) = true :=
                        (f64IsFinite_iff_expMask _).mpr hcpLo
                      have hpHiF : f64IsFinite (ivNextUp rPv) = true :=
                        (f64IsFinite_iff_expMask _).mpr hcpHi
                      have hvLoNF : f64IsFinite (ivNextDn rVLo) = true :=
                        (f64IsFinite_iff_expMask _).mpr hcvLo
                      have hvHiNF : f64IsFinite (ivNextUp r) = true :=
                        (f64IsFinite_iff_expMask _).mpr hc
                      have hpLoLe := sound_nextDn_fmul hxF htF hrPv hpLoF
                      have hpHiGe := sound_nextUp_fmul hxF htF hrPv hpHiF
                      have hvLoNLe := sound_nextDn_fadd hvLoF hpLoF hrVLo hvLoNF
                      have hvHiNGe := sound_nextUp_fadd hvHiF hpHiF hrVHi hvHiNF
                      have hstep := rangeSum_step (Nat.zero_le _) hiLt (fun k => P.X k jFin * θ k)
                      rw [hi1]
                      refine ⟨by omega, hvLoNF, hvHiNF,
                        by rw [hstep, ← hxV, ← htV]; grind, by rw [hstep, ← hxV, ← htV]; grind,
                        fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB => ?_⟩
                      have ⟨hTLo, hTHi⟩ := hvTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
                      have hS := ldl_xt_step_tight hL0Val hReg hθB hiLt jFin
                        hvLoF hvHiF hxF htF hxV htV hrPv hrVLo hrVHi hTLo hvLoU hvHiL hTHi
                      exact ⟨hS.2.2.2.2.1, hS.2.2.2.2.2⟩
                  all_goals
                    tactic =>
                      apply hRetErr bwenErrDualNonfin
                      · unfold LdlExpMem ivNInfBits bwenErrDualNonfin; framecalc
                      · rintro ⟨_, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hRegOr, hθA⟩
                        rcases hRegOr with ⟨hReg, _⟩ | ⟨_, hall0⟩
                        · have hθB : ∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg := fun k => (hθA k).2
                          have ⟨hTLo, hTHi⟩ := hvTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
                          have hS := ldl_xt_step_tight hL0Val hReg hθB hiLt jFin
                            hvLoF hvHiF hxF htF hxV htV (by assumption) (by assumption)
                            (by assumption) hTLo hvLoU hvHiL hTHi
                          first
                          | exact ((f64IsFinite_iff_expMask _).mp hS.1) (by assumption)
                          | exact ((f64IsFinite_iff_expMask _).mp hS.2.1) (by assumption)
                          | exact ((f64IsFinite_iff_expMask _).mp hS.2.2.1) (by assumption)
                          | exact ((f64IsFinite_iff_expMask _).mp hS.2.2.2.1) (by assumption)
                        · exact absurd (hall0 jFin) (by rw [ha1]; decide)
            · -- Exit inner dot loop `i = n`: `half_conj_hi`, join `cj`, accumulate `flLo, cjHi`
              fcall hUp; fsteps_nogrp; fcall hUp; fsteps_nogrp
              fcall hHalfConj; fsteps_nogrp; fcall hHalfConj
              fstep; fsteps_nogrp
              · -- Both `psi_p` and `psi_n` finite -> join `cj = max`, accumulate `flLo, cjHi`
                ftactic =>
                  rename_i rCp hrCp hrCn psiP hPsiP1 hPsiP2 psiN hPsiN1 hPsiN2 hpF0
                  have hpF : f64IsFinite psiP = true := (f64IsFinite_iff_expMask _).mpr hpF0
                  have hnF : f64IsFinite psiN = true := (f64IsFinite_iff_expMask _).mpr hc
                  refine wp_join_same (ts := [f64])
                    (fun (cjW, ()) => cjW = if fcmpLeaf .gt .d psiP psiN then psiP else psiN)
                    ?_ ?_
                  · rintro Jcj ⟨cjW, ⟨⟩⟩ hcjEq
                    sym =>
                      fsteps_nogrp; fcall hDn; fsteps_nogrp; fcall hUp; fsteps
                      · -- Both `flLo'` and `cjHi'` finite -> jump `hJ2Step`
                        tactic =>
                          rename_i rFl hrFl hrCj hflNF0
                          subst hcjEq
                          have hiEq : i.toNat = P.n := by omega
                          rw [hiEq, ldl_xtVec_eq_rangeSum] at hvLoU hvHiL
                          have hflNF : f64IsFinite (ivNextDn rFl) = true :=
                            (f64IsFinite_iff_expMask _).mpr hflNF0
                          have hcjNF : f64IsFinite (ivNextUp r) = true :=
                            (f64IsFinite_iff_expMask _).mpr hc
                          have hPS := hPsiP1 hpF; have hNS := hPsiN1 hnF
                          have hcpGe := sound_nextUp_fsub hvHiF hlpF hrCp hPS.1
                          have hnvLoF : f64IsFinite (vLo ^^^ 0x8000000000000000#64) = true := by
                            rw [f64IsFinite_fneg]; exact hvLoF
                          have hcnGe := sound_nextUp_fsub hnvLoF hlnF hrCn hNS.1
                          have hflNLe := sound_nextDn_fadd hflF hl0F hrFl hflNF
                          let cjW := if fcmpLeaf .gt .d psiP psiN then psiP else psiN
                          have hcjWF : f64IsFinite cjW = true := by
                            dsimp only [cjW]; split <;> assumption
                          have hcjNGe := sound_nextUp_fadd hcjF hcjWF hrCj hcjNF
                          have hCjS := ldl_coord_conj_sound (P := P) (θ := θ) jFin
                            hvLoU hvHiL hlpV hlnV hrhoV
                            (hCoordVal jFin).2.2.2.2.2.2.1 (hCoordVal jFin).2.2.2.2.2.2.2
                            hloF hhiF hcpGe hcnGe hPS.2.2.2.2.2 hNS.2.2.2.2.2 hpF hnF
                          let C' : Fin P.p → Rat :=
                            fun k => if k = jFin then f64ValRat cjW else C k
                          have hflStep := rangeSum_step (Nat.zero_le _) hjLt
                            (fun k => if a k = .fixed1 then lam0 k else 0)
                          have hcjStep := rangeSum_step (Nat.zero_le _) hjLt
                            (fun k => if a k = .fixed1 then C' k else 0)
                          have hcjCongr : rangeSum 0 j.toNat
                              (fun k => if a k = .fixed1 then C' k else 0) =
                              rangeSum 0 j.toNat (fun k => if a k = .fixed1 then C k else 0) := by
                            unfold rangeSum; refine finSum_congr fun k => ?_
                            by_cases hk : 0 ≤ k.val ∧ k.val < j.toNat
                            · simp only [hk.1, hk.2, and_self, ↓reduceIte]
                              have hkl : k.val < j.toNat := hk.2
                              have hne : k ≠ jFin := fun h => by
                                subst h; dsimp only [jFin] at hkl; omega
                              simp [C', hne]
                            · rw [ite_eq_right hk, ite_eq_right hk]
                          have hflBound : f64ValRat (ivNextDn rFl) ≤
                              rangeSum 0 (j.toNat + 1)
                                (fun k => if a k = .fixed1 then lam0 k else 0) := by
                            rw [hflStep]; simp only [show a ⟨j.toNat, hjLt⟩ = .fixed1 from ha1,
                              ↓reduceIte]
                            rw [hl0V] at hflNLe; dsimp only [jFin] at hflNLe
                            exact (fun h1 h2 => by grind :
                              ∀ {x y z w : Rat}, x ≤ y + z → y ≤ w → x ≤ w + z) hflNLe hflU
                          have hcjBound :
                              rangeSum 0 (j.toNat + 1)
                                (fun k => if a k = .fixed1 then C' k else 0) ≤
                              f64ValRat (ivNextUp r) := by
                            rw [hcjStep, hcjCongr]
                            simp only [show a ⟨j.toNat, hjLt⟩ = .fixed1 from ha1, ↓reduceIte]
                            have hC'j : C' ⟨j.toNat, hjLt⟩ = f64ValRat cjW := by
                              dsimp only [C', jFin]; rw [ite_eq_left rfl]
                            rw [hC'j]
                            exact (fun h1 h2 => by grind :
                              ∀ {x y z w : Rat}, x ≤ y → y + z ≤ w → x + z ≤ w) hcjL hcjNGe
                          refine ⟨hflNF, hcjNF, (by rw [ha1]; intro h; cases h),
                            (fun _ => hrhoV ▸ hPS.2.2.1),
                            (fun hall => absurd (hall jFin (show jFin.val < j.toNat + 1 by
                              dsimp only [jFin]; omega)) (by rw [ha1]; decide)),
                            ⟨C', (fun k hk ha1k => by
                              by_cases hkj : k = jFin
                              · subst hkj; simp only [C', ↓reduceIte]; exact hCjS
                              · simp only [C', hkj, ↓reduceIte]
                                exact hCSound k (by
                                  have : k.val ≠ j.toNat := fun h => hkj (Fin.ext h); omega) ha1k),
                              hflBound, hcjBound⟩,
                            fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB => ?_⟩
                          have ⟨hTLo, hTHi⟩ :=
                            hvTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
                          rw [hiEq, ldl_xtVec_eq_rangeSum] at hTLo hTHi
                          have hPsiT := ldl_fixed1_psi_tight hL0Val hReg hθB jFin
                            hvLoF hvHiF hlpF hlpV hlnF hlnV hrhoF hrhoV hloF hhiF
                            (hCoordVal jFin).2.2.2.2.2.2.1 (hCoordVal jFin).2.2.2.2.2.2.2
                            hTLo hvLoU hvHiL hTHi hrCp hrCn hPsiP2 hPsiN2
                          have ⟨hFlPrev, hCjPrevNN, hCjPrevU⟩ :=
                            hTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
                          have hFlStepT := ldl_fixed1_fl_step_tight hL0Val hReg hjLt ha1
                            hflF hl0F hl0V hrFl hFlPrev hflU
                          have hCjStepT := leaf_dual_conj_sum_step hL0Val hReg hθB jFin
                            hcjF hcjWF hrCj ha1 hPsiT.2.2.2.1 hPsiT.2.2.2.2
                            hCjPrevNN hCjPrevU
                          exact ⟨hFlStepT.2,
                            Rat.le_trans (Rat.add_nonneg hCjPrevNN hPsiT.2.2.2.1) hCjStepT.2.1,
                            hCjStepT.2.2⟩
                      all_goals
                        tactic =>
                          apply hRetErr bwenErrDualNonfin
                          · unfold LdlExpMem ivNInfBits bwenErrDualNonfin; framecalc
                          · rintro ⟨_, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hRegOr, hθA⟩
                            rcases hRegOr with ⟨hReg, _⟩ | ⟨_, hall0⟩
                            · subst hcjEq
                              have hθB : ∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg :=
                                fun k => (hθA k).2
                              have hiEq : i.toNat = P.n := by omega
                              rw [hiEq, ldl_xtVec_eq_rangeSum] at hvLoU hvHiL
                              have ⟨hTLo, hTHi⟩ :=
                                hvTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
                              rw [hiEq, ldl_xtVec_eq_rangeSum] at hTLo hTHi
                              have ⟨hFlPrev, hCjPrevNN, hCjPrevU⟩ :=
                                hTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
                              have hFlStepT := ldl_fixed1_fl_step_tight hL0Val hReg hjLt ha1
                                hflF hl0F hl0V (by assumption) hFlPrev hflU
                              have hPsiT := ldl_fixed1_psi_tight hL0Val hReg hθB jFin
                                hvLoF hvHiF hlpF hlpV hlnF hlnV hrhoF hrhoV hloF hhiF
                                (hCoordVal jFin).2.2.2.2.2.2.1 (hCoordVal jFin).2.2.2.2.2.2.2
                                hTLo hvLoU hvHiL hTHi hrCp hrCn hPsiP2 hPsiN2
                              have hCjStepT := leaf_dual_conj_sum_step hL0Val hReg hθB jFin
                                hcjF hPsiT.2.2.1 (by assumption) ha1 hPsiT.2.2.2.1 hPsiT.2.2.2.2
                                hCjPrevNN hCjPrevU
                              first
                              | exact ((f64IsFinite_iff_expMask _).mp hFlStepT.1) (by assumption)
                              | exact ((f64IsFinite_iff_expMask _).mp hCjStepT.1) (by assumption)
                            · exact absurd (hall0 jFin) (by rw [ha1]; decide)
                  · intro Jcj hJcj
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [ite_eq_left (by assumption)]
                      · tactic =>
                          have hF : fcmpLeaf .gt .d psiP psiN = false := by assumption
                          rw [ite_eq_right (by rw [hF]; decide)]
              -- 2 non-finite error branches (`!finite psi_p` or `!finite psi_n`)
              all_goals
                tactic =>
                  apply hRetErr bwenErrDualInfeas
                  · unfold LdlExpMem ivNInfBits bwenErrDualInfeas; framecalc
                  · rintro ⟨_, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hRegOr, hθA⟩
                    rcases hRegOr with ⟨hReg, _⟩ | ⟨_, hall0⟩
                    · have hθB : ∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg := fun k => (hθA k).2
                      have hiEq : i.toNat = P.n := by omega
                      rw [hiEq, ldl_xtVec_eq_rangeSum] at hvLoU hvHiL
                      have ⟨hTLo, hTHi⟩ := hvTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
                      rw [hiEq, ldl_xtVec_eq_rangeSum] at hTLo hTHi
                      have hPsiT := ldl_fixed1_psi_tight hL0Val hReg hθB jFin
                        hvLoF hvHiF hlpF hlpV hlnF hlnV hrhoF hrhoV hloF hhiF
                        (hCoordVal jFin).2.2.2.2.2.2.1 (hCoordVal jFin).2.2.2.2.2.2.2
                        hTLo hvLoU hvHiL hTHi (by assumption) (by assumption)
                        (by assumption) (by assumption)
                      first
                      | exact ((f64IsFinite_iff_expMask _).mp hPsiT.1) (by assumption)
                      | exact ((f64IsFinite_iff_expMask _).mp hPsiT.2.1) (by assumption)
                    · exact absurd (hall0 jFin) (by rw [ha1]; decide)
    -- 3 guard failures (`!(rho > 0)`, `!finite lo`, `!finite hi`) -> impossible!
    all_goals
      tactic =>
        apply hRetErr bwenErrDualInfeas
        · unfold LdlExpMem ivNInfBits bwenErrDualInfeas; framecalc
        · rintro ⟨_, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hRegOr, _⟩
          rcases hRegOr with ⟨hReg, _⟩ | ⟨_, hall0⟩
          · have hrhoF : f64IsFinite (pb.rhoWs.getD j.toNat 0#64) = true :=
              (hCoordVal jFin).2.2.2.2.1
            have hrhoPos : 0 < f64ValRat (pb.rhoWs.getD j.toNat 0#64) := by
              rw [(hCoordVal jFin).2.2.2.2.2.1]
              exact rat_lt_of_lt_of_le hReg.1 (Rg.hrhoLo jFin)
            have hloD : decodeLoBound (pb.loWs.getD j.toNat 0#64) = some (some (loVal jFin)) := by
              rw [(hCoordVal jFin).2.2.2.2.2.2.1, hlo jFin]
            have hhiD : decodeHiBound (pb.hiWs.getD j.toNat 0#64) = some (some (hiVal jFin)) := by
              rw [(hCoordVal jFin).2.2.2.2.2.2.2, hhi jFin]
            have hloF := (decodeLo_finite_of_some hloD).1
            have hhiF := (decodeHi_finite_of_some hhiD).1
            first
            | exact ((f64IsFinite_iff_expMask _).mp hloF) (by assumption)
            | exact ((f64IsFinite_iff_expMask _).mp hhiF) (by assumption)
            | exact Bool.noConfusion
                (((fcmpLeaf_gt_zero_iff hrhoF).mpr hrhoPos).symm.trans
                  (by assumption) : true = false)
          · exact absurd (hall0 jFin) (by rw [ha1]; decide)

/-! ## 4. Phase 2b: Coordinate Loop & Final `D_lo` (`ldl_coord_loop_wp`) -/

set_option maxHeartbeats 400000 in
private theorem ldl_coord_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hHalfConj : Γ.Has "bwen_l0_vsolv_half_conj_hi" bwenL0VsolvHalfConjHiSpec)
    {probPtr lam0Ptr assignPtr thetaPtr outPtr nBV pBV iDead dfLo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws thetaWs : List (BitVec 64)} {assignBs : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {Rrest : Mem 64 → Prop} {mem : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hassLen : P.p ≤ assignBs.length)
    (hthetaLen : thetaWs.length = P.n)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hThetaFin : ∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true)
    (hdfF : f64IsFinite dfLo = true)
    (hdfLe : f64ValRat dfLo ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
        (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)))
    (hdfReg : ∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
      (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ i : Fin P.n, (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg) →
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      let M_rh := l0LeafMrHat Rg
      let M_yt := (P.n : Rat) * Rg.M_y * M_rh
      let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64)
      let M_tt := (P.n : Rat) * ratSq M_rh
      let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
      let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
      let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
      let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
      dot P.y θ - (1 / 2) * normSq θ - dualFitErr ≤ f64ValRat dfLo ∧
      (f64ValRat dfLo).abs ≤ M_df + dualFitErr)
    (hmExp : LdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps pb lam0Ws thetaWs
      assignBs out0 Rrest mem)
    (hRetErr : ∀ (e : BitVec 64) (m' : Mem 64),
      LdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps pb lam0Ws thetaWs assignBs
        { out0 with D_lo := ivNInfBits, errCode := e } Rrest m' →
      ¬LdlReg P lam0 assignBs thetaWs → Q (false, ()) m')
    (hRetOk : ∀ (dLo : BitVec 64) (m' : Mem 64),
      LdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps pb lam0Ws thetaWs assignBs
        { out0 with D_lo := dLo } Rrest m' →
      f64IsFinite dLo = true →
      (∀ q : Fin P.p, decodeAssign P.p assignBs q = .fixed1 → 0 < P.rho q) →
      L0NodeDualCert P lam0 (decodeAssign P.p assignBs)
        (fun i => f64ValRat (thetaWs.getD i.val 0#64)) (f64ValRat dLo) →
      (∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
        (∀ i : Fin P.n, (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg) →
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
        Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0LeafDualFpErr Rg M_lam0 ≤
          f64ValRat dLo) →
      (∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        (∀ q : Fin P.p, decodeAssign P.p assignBs q = .fixed0) →
        (∀ i : Fin P.n, (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg) →
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
        Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0EmptyLeafDualFpErr Rg ≤
          f64ValRat dLo) →
      Q (true, ()) m') :
    wp Γ Q X
      (ldlLoopSub probPtr lam0Ptr assignPtr thetaPtr outPtr nBV pBV iDead dfLo) mem := by
  subst hnBV; subst hpBV
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hxLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hlpLen : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnLen : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoLen : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloLen : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiLen : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoordVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let a := decodeAssign P.p assignBs
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  unfold LdlExpMem at hmExp
  unfold ldlLoopSub
  refine wp_loop_inv_same (ts := [i64, f64, f64, i64])
    (fun (_, flLo, cjHi, j, ()) => j.toNat ≤ P.p ∧
      f64IsFinite flLo = true ∧ f64IsFinite cjHi = true ∧
      (∀ k : Fin P.p, k.val < j.toNat → a k ≠ .undec) ∧
      (∀ k : Fin P.p, k.val < j.toNat → a k = .fixed1 → 0 < P.rho k) ∧
      ((∀ k : Fin P.p, k.val < j.toNat → a k = .fixed0) → flLo = 0#64 ∧ cjHi = 0#64) ∧
      (∃ C : Fin P.p → Rat,
        (∀ k : Fin P.p, k.val < j.toNat → a k = .fixed1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            P.xtVec θ k * z ≤ P.penCoord k z + C k) ∧
        f64ValRat flLo ≤ rangeSum 0 j.toNat (fun k => if a k = .fixed1 then lam0 k else 0) ∧
        rangeSum 0 j.toNat (fun k => if a k = .fixed1 then C k else 0) ≤ f64ValRat cjHi) ∧
      LdlLoop2Tight P lam0 a θ j.toNat flLo cjHi)
    (fun (_, _, _, j, ()) => P.p - j.toNat)
    (fun J2 hJ2 => ?_) (fun J2 (_, flLo, cjHi, j, ()) hinv2 ih2 => ?_)
  · sym =>
      fsteps
      tactic =>
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        have h0n : ((0 : BitVec 64)).toNat = 0 := rfl
        refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero,
          fun _ h => by simp at h, fun _ h _ => by simp at h, fun _ => ⟨rfl, rfl⟩,
          ⟨fun _ => 0, fun _ h => by simp at h,
            by rw [hz0, h0n, ldl_rangeSum_zero]; exact Rat.le_refl,
            by rw [hz0, h0n, ldl_rangeSum_zero]; exact Rat.le_refl⟩,
          fun _ _ _ _ _ Rg _ _ _ => ?_⟩
        intro B M_l0s M_v M_cj1
        rw [hz0, h0n, ldl_rangeSum_zero, ldl_rangeSum_zero]
        change 0 - 0 * (8 * u64 * M_l0s + 8 * eta64) ≤ 0 ∧ 0 ≤ (0 : Rat) ∧
          0 ≤ 0 + 0 * (l0LeafHalfConjErr Rg + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)
        rw [Rat.zero_mul, Rat.zero_mul, Rat.sub_self, Rat.add_zero]
        exact ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
  · rcases hinv2 with ⟨hjLe, hflF, hcjF, hLeafSoFar, hRhoSoFar, hAll0SoFar,
      ⟨C, hCSound, hflU, hcjL⟩, hTight⟩
    sym =>
      fsteps_nogrp
      · -- `j < p`: step into `if (st == FIXED1) ... else if (st != FIXED0) ...` join
        fstep
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
          let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
          have hstE : assignBs[j.toNat]'(by omega) = assignBs.getD j.toNat 0#8 :=
            getElem_eq_getD assignBs 0#8 (by omega) rfl
          have hJ2Step : ∀ (iN flN cjN : BitVec 64),
              LdlStepPost P lam0 assignBs thetaWs j.toNat hjLt flN cjN →
              J (iN, flN, cjN, ()) mem := fun iN flN cjN ⟨h1, h2, h3, hRhoJ, hAll0J, h4, h5⟩ => by
            apply hJ (iN, flN, cjN, ()) mem
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic =>
                  rw [hj1]
                  exact ⟨by omega, h1, h2,
                    fun k hk => by
                      by_cases hkj : k.val = j.toNat
                      · have : k = jFin := Fin.ext hkj; subst this; exact h3
                      · exact hLeafSoFar k (by omega),
                    fun k hk h1k => by
                      by_cases hkj : k.val = j.toNat
                      · have : k = jFin := Fin.ext hkj; subst this; exact hRhoJ h1k
                      · exact hRhoSoFar k (by omega) h1k,
                    hAll0J, h4, h5⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `st == L0_VSOLV_FIXED1` (`2#8`) -> dispatch to `ldl_fixed1_body_wp`!
              ftactic =>
                have ha1 : a ⟨j.toNat, hjLt⟩ = .fixed1 := by
                  have h232 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) = 2#32 :=
                    by assumption
                  have h28 : assignBs[j.toNat]'(by omega) = 2#8 := by bv_omega
                  dsimp only [a, decodeAssign, decodeNodeState]; rw [← hstE, h28]; rfl
                exact ldl_fixed1_body_wp hUp hDn hHalfConj rfl hVal hL0Val hlamLen hthetaLen
                  hlamVal hThetaFin hjLt ha1
                  (getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl)
                  (getElem_eq_getD pb.loWs 0#64 (by omega) rfl)
                  (getElem_eq_getD pb.hiWs 0#64 (by omega) rfl)
                  hflF hcjF hCSound hflU hcjL hTight hmExp hRetErr hJ2Step
            · -- `st != L0_VSOLV_FIXED1` and `st != L0_VSOLV_FIXED0` (i.e. `UNDEC`) -> error!
              tactic =>
                apply hRetErr bwenErrDualInfeas
                · unfold LdlExpMem ivNInfBits bwenErrDualInfeas; framecalc
                · rintro ⟨_, _, _, _, _, _, _, _, hRegOr, _⟩
                  have hne2 : assignBs[j.toNat]'(by omega) ≠ 2#8 := by
                    have hne32 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) ≠ 2#32 :=
                      by assumption
                    intro h; apply hne32; rw [h]; decide
                  have hne1 : assignBs[j.toNat]'(by omega) ≠ 1#8 := by
                    have hne32 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) ≠ 1#32 :=
                      by assumption
                    intro h; apply hne32; rw [h]; decide
                  have haU : a jFin = .undec := by
                    dsimp only [a, decodeAssign, decodeNodeState, jFin]
                    rw [← hstE]; simp [hne1, hne2]
                  rcases hRegOr with ⟨_, hLeaf⟩ | ⟨_, hall0⟩
                  · exact hLeaf jFin haU
                  · have h0 := hall0 jFin; dsimp only [a] at haU; rw [haU] at h0; cases h0
            · -- `st == L0_VSOLV_FIXED0` -> unchanged `flLo, cjHi`
              tactic =>
                have h132 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) = 1#32 :=
                  by assumption
                have h18 : assignBs[j.toNat]'(by omega) = 1#8 := by bv_omega
                have ha0 : a ⟨j.toNat, hjLt⟩ = .fixed0 := by
                  dsimp only [a, decodeAssign, decodeNodeState]; rw [← hstE, h18]; rfl
                have h0step := ldl_fixed0_step hjLt hL0Val ha0 hflF hcjF hCSound hflU hcjL hTight
                exact ⟨h0step.1, h0step.2.1, h0step.2.2.1,
                  (fun h1 => by dsimp only [a] at ha0; rw [ha0] at h1; cases h1),
                  fun hall => hAll0SoFar (fun k hk => hall k (by omega)),
                  h0step.2.2.2.1, h0step.2.2.2.2⟩
      · -- Exit Loop 2 (`j = p`): `base_lo`, `D_lo`
        fcall hDn; fsteps_nogrp; fcall hDn; fsteps
        · -- Both `base_lo` and `D_lo` finite -> write `out->D_lo = D_lo`, return `true`!
          tactic =>
            rename_i rBase hrBase hrD hbaseF0 _m' _hm'
            have hjEq : j.toNat = P.p := by omega
            rw [hjEq, ldl_rangeSum_full] at hflU hcjL
            have hbF : f64IsFinite (ivNextDn rBase) = true :=
              (f64IsFinite_iff_expMask _).mpr hbaseF0
            have hdF : f64IsFinite (ivNextDn r) = true :=
              (f64IsFinite_iff_expMask _).mpr hc
            have hbLe := sound_nextDn_fadd hdfF hflF hrBase hbF
            have hdLe := sound_nextDn_fsub hbF hcjF hrD hdF
            apply hRetOk (ivNextDn r)
            · unfold LdlExpMem; framecalc
            · exact hdF
            · exact fun q h1 => hRhoSoFar q (by omega) h1
            · exact ldl_exit_cert hdfLe hflU hcjL hbLe hdLe (fun k => hLeafSoFar k (by omega))
                (fun k hk => hCSound k (by omega) hk)
            · intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hθB
              have hDfR := hdfReg loVal hiVal hlo hhi hcurv Rg M_lam0
                ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩ hθB
              have ⟨hFlR, hCjNN, hCjR⟩ := hTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
              rw [hjEq, ldl_rangeSum_full] at hFlR hCjR
              have hFin := leaf_dual_final_step hl0 hReg hLeaf hθB hdfF hflF hcjF
                hrBase hrD hDfR ⟨hFlR, hflU⟩ ⟨hCjNN, hCjR⟩
              exact ⟨hFin.2.2.1, hFin.2.2.2⟩
            · intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hall0 hθB
              have hDfR := hdfReg loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hθB
              have ⟨hfl0, hcj0⟩ := hAll0SoFar (fun k _ => hall0 k)
              rw [hfl0] at hrBase; rw [hcj0] at hrD
              have hFin := l0_empty_leaf_dual_final_step hl0 hall0 hdfF hrBase hrD hDfR
              exact ⟨hFin.2.2.1, hFin.2.2.2⟩
        -- 2 non-finite error branches (`!finite base_lo` or `!finite D_lo`)
        all_goals
          tactic =>
            apply hRetErr bwenErrDualNonfin
            · unfold LdlExpMem ivNInfBits bwenErrDualNonfin; framecalc
            · rintro ⟨hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hRegOr, hθA⟩
              have hθB : ∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg := fun k => (hθA k).2
              have hjEq : j.toNat = P.p := by omega
              rcases hRegOr with ⟨hReg, hLeaf⟩ | ⟨hBaseReg, hall0⟩
              · rw [hjEq, ldl_rangeSum_full] at hflU
                have hDfR := hdfReg loVal hiVal hlo hhi hcurv Rg M_lam0
                  ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩ hθB
                have ⟨hFlR, hCjNN, hCjR⟩ := hTight loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
                rw [hjEq, ldl_rangeSum_full] at hFlR hCjR
                have hFin := leaf_dual_final_step hl0 hReg hLeaf hθB hdfF hflF hcjF
                  (by assumption) (by assumption) hDfR ⟨hFlR, hflU⟩ ⟨hCjNN, hCjR⟩
                first
                | exact ((f64IsFinite_iff_expMask _).mp hFin.1) (by assumption)
                | exact ((f64IsFinite_iff_expMask _).mp hFin.2.1) (by assumption)
              · have hDfR := hdfReg loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hθB
                have ⟨hfl0, hcj0⟩ := hAll0SoFar (fun k _ => hall0 k)
                subst hfl0; subst hcj0
                have hFin := l0_empty_leaf_dual_final_step hl0 hall0 hdfF
                  (by assumption) (by assumption) hDfR
                first
                | exact ((f64IsFinite_iff_expMask _).mp hFin.1) (by assumption)
                | exact ((f64IsFinite_iff_expMask _).mp hFin.2.1) (by assumption)

/-! ## 4. Phase 1 & Entry: `bwen_l0_vsolv_leaf_dual_lower_wp` -/

set_option maxHeartbeats 400000 in
public theorem bwen_l0_vsolv_leaf_dual_lower_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hHalfConj : Γ.Has "bwen_l0_vsolv_half_conj_hi" bwenL0VsolvHalfConjHiSpec) :
    ∀ xs m Q X, bwenL0VsolvLeafDualLowerSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_leaf_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, assignPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, thetaWs, assignBs, out0, R, hm, hVal, hL0Val,
      hlamLen, hassLen, _hassLt, hthetaLen, hlamVal, hQ⟩
  unfold Func.wp bwen_l0_vsolv_leaf_dual_lower_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hyLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  obtain ⟨Rrest, hMemEq⟩ := ldl_mem_equiv probPtr lam0Ptr assignPtr thetaPtr outPtr
    ps pb lam0Ws thetaWs assignBs R
  have hmSaved : LdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps pb lam0Ws thetaWs
      assignBs out0 Rrest mem := (hMemEq out0 mem).mp hm
  have hRetErr : ∀ (e : BitVec 64) (m' : Mem 64),
      LdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps pb lam0Ws thetaWs assignBs
        { out0 with D_lo := ivNInfBits, errCode := e } Rrest m' →
      ¬LdlReg P lam0 assignBs thetaWs → Q (false, ()) m' := fun e m' hm' hno =>
    hQ false { out0 with D_lo := ivNInfBits, errCode := e } m' ((hMemEq _ m').mpr hm')
      (fun h => nomatch h)
      (fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hθA =>
        False.elim (hno ⟨hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
          Or.inl ⟨hReg, hLeaf⟩, hθA⟩))
      (fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hall0 hθA =>
        False.elim (hno ⟨hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
          Or.inr ⟨hBaseReg, hall0⟩, hθA⟩))
  have hRetOk : ∀ (dLo : BitVec 64) (m' : Mem 64),
      LdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps pb lam0Ws thetaWs assignBs
        { out0 with D_lo := dLo } Rrest m' →
      f64IsFinite dLo = true →
      (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) →
      (∀ q : Fin P.p, decodeAssign P.p assignBs q = .fixed1 → 0 < P.rho q) →
      L0NodeDualCert P lam0 (decodeAssign P.p assignBs) θ (f64ValRat dLo) →
      (∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
        (∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat Rg) →
        let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
        Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0LeafDualFpErr Rg M_lam0 ≤
          f64ValRat dLo) →
      (∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        (∀ q : Fin P.p, decodeAssign P.p assignBs q = .fixed0) →
        (∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat Rg) →
        let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
        Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0EmptyLeafDualFpErr Rg ≤
          f64ValRat dLo) →
      Q (true, ()) m' := fun dLo m' hm' hdF hθF hRhoPos hCert hTight hEmptyTight =>
    hQ true { out0 with D_lo := dLo } m' ((hMemEq _ m').mpr hm')
      (fun _ => ⟨hdF, hθF, hRhoPos, hCert⟩)
      (fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hθA =>
        have ⟨h1, h2⟩ := hTight hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
          (fun i => (hθA i).2)
        ⟨rfl, h1, h2⟩)
      (fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hall0 hθA =>
        have ⟨h1, h2⟩ := hEmptyTight hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hall0
          (fun i => (hθA i).2)
        ⟨rfl, h1, h2⟩)
  clear hm
  have hmExp := hmSaved
  unfold LdlExpMem at hmExp
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [f64, f64, i64])
        (fun (ytLo, ttHi, i, ()) => i.toNat ≤ P.n ∧
          f64IsFinite ytLo = true ∧ f64IsFinite ttHi = true ∧
          (∀ k : Fin P.n, k.val < i.toNat → f64IsFinite (thetaWs.getD k.val 0#64) = true) ∧
          f64ValRat ytLo ≤ rangeSum 0 i.toNat (fun k => P.y k * θ k) ∧
          rangeSum 0 i.toNat (fun k => ratSq (θ k)) ≤ f64ValRat ttHi ∧
          LdlLoop1Tight P lam0 θ i.toNat ytLo ttHi)
        (fun (_, _, i, ()) => P.n - i.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (ytLo, ttHi, i, ()) hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic =>
            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            have h0n : ((0 : BitVec 64)).toNat = 0 := rfl
            refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero,
              fun _ h => by simp at h,
              by rw [hz0, h0n, ldl_rangeSum_zero]; exact Rat.le_refl,
              by rw [hz0, h0n, ldl_rangeSum_zero]; exact Rat.le_refl,
              fun _ _ _ _ _ _ _ _ _ => ?_⟩
            rw [hz0, h0n, ldl_rangeSum_zero, ldl_rangeSum_zero]
            intro M_yt M_tt
            change 0 - 0 * (20 * u64 * M_yt + 20 * eta64) ≤ 0 ∧
              0 ≤ 0 + 0 * (20 * u64 * M_tt + 20 * eta64)
            rw [Rat.zero_mul, Rat.zero_mul, Rat.sub_self, Rat.add_zero]
            exact ⟨Rat.le_refl, Rat.le_refl⟩
      · rcases hinv1 with ⟨hiLe, hytF, httF, hThetaSoFar, hytU, httL, hTight1⟩
        sym =>
          fsteps_nogrp
          · -- `i < n` & `iv_is_finite(ti)` -> compute `p_yt, p_tt, yt_lo, tt_hi`
            fcall hDn; fsteps_nogrp; fcall hUp; fsteps_nogrp
            fcall hDn; fsteps_nogrp; fcall hUp; fsteps
            · tactic =>
                have hiLt : i.toNat < P.n := by omega
                have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                rw [hi1]; omega
            · tactic =>
                rename_i htiF0 rPyt hrPyt rPtt hrPtt rYt hrYt hrTt hpYtF0 hpTtF0 hytNF0
                have hiLt : i.toNat < P.n := by omega
                have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
                have htE : thetaWs[i.toNat]'(by omega) = thetaWs.getD i.toNat 0#64 :=
                  getElem_eq_getD thetaWs 0#64 (by omega) rfl
                have hyE : pb.yWs[i.toNat]'(by omega) = pb.yWs.getD i.toNat 0#64 :=
                  getElem_eq_getD pb.yWs 0#64 (by omega) rfl
                have htF : f64IsFinite (thetaWs[i.toNat]'(by omega)) = true :=
                  (f64IsFinite_iff_expMask _).mpr htiF0
                have htV : f64ValRat (thetaWs[i.toNat]'(by omega)) = θ iFin := by rw [htE]
                have hyF : f64IsFinite (pb.yWs[i.toNat]'(by omega)) = true := by
                  rw [hyE]; exact (hyVal iFin).1
                have hyV : f64ValRat (pb.yWs[i.toNat]'(by omega)) = P.y iFin := by
                  rw [hyE]; exact (hyVal iFin).2
                have hpYtF : f64IsFinite (ivNextDn rPyt) = true :=
                  (f64IsFinite_iff_expMask _).mpr hpYtF0
                have hpTtF : f64IsFinite (ivNextUp rPtt) = true :=
                  (f64IsFinite_iff_expMask _).mpr hpTtF0
                have hytNF : f64IsFinite (ivNextDn rYt) = true :=
                  (f64IsFinite_iff_expMask _).mpr hytNF0
                have httNF : f64IsFinite (ivNextUp r) = true :=
                  (f64IsFinite_iff_expMask _).mpr hc
                have hpYtLe := sound_nextDn_fmul hyF htF hrPyt hpYtF
                have hpTtGe := sound_nextUp_fmul htF htF hrPtt hpTtF
                have hytNLe := sound_nextDn_fadd hytF hpYtF hrYt hytNF
                have httNGe := sound_nextUp_fadd httF hpTtF hrTt httNF
                have hytStep := rangeSum_step (Nat.zero_le _) hiLt (fun k => P.y k * θ k)
                have httStep := rangeSum_step (Nat.zero_le _) hiLt (fun k => ratSq (θ k))
                rw [hi1]
                refine ⟨by omega, hytNF, httNF, fun k hk => ?_,
                  by rw [hytStep, ← hyV, ← htV]; grind,
                  by rw [httStep, show ratSq (θ ⟨i.toNat, hiLt⟩) =
                       f64ValRat (thetaWs[i.toNat]'(by omega)) *
                       f64ValRat (thetaWs[i.toNat]'(by omega)) by rw [htV]; rfl]; grind,
                  fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB => ?_⟩
                · by_cases hki : k.val = i.toNat
                  · rw [← getElem_eq_getD thetaWs 0#64 (by omega) hki.symm]; exact htF
                  · exact hThetaSoFar k (by omega)
                · have hBds := l0_regime_pow2_bounds Rg hL0Val.2.2.1
                  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := by
                    rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr Rg.hDims.2.1
                  have hmrhNN := l0LeafMrHat_nonneg Rg
                  have hMytNN : 0 ≤ (P.n : Rat) * Rg.M_y * l0LeafMrHat Rg :=
                    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMy) hmrhNN
                  have hMyt634 : (P.n : Rat) * Rg.M_y * l0LeafMrHat Rg ≤ pow2Z 634 := by
                    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMy hnLe20
                      Rg.hNoOverflow.2.1 (c := 220) (by omega)
                    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMy) hmrhNN h1
                      hBds.2.2.2.1 (c := 634) (by omega)
                  have hMttNN : 0 ≤ (P.n : Rat) * ratSq (l0LeafMrHat Rg) :=
                    Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
                  have hMtt848 : (P.n : Rat) * ratSq (l0LeafMrHat Rg) ≤ pow2Z 848 := by
                    have h1 := pow2Z_mul_le hmrhNN hmrhNN hBds.2.2.2.1 hBds.2.2.2.1
                      (c := 828) (by omega)
                    exact pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hnLe20 h1
                      (c := 848) (by omega)
                  have ⟨hYtP, hTtP⟩ := hTight1 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hθB
                  have hYtT := iv_signed_dn_step hytF hyF htF hrPyt hrYt hiLt P.hn.2 hMytNN
                    (Rat.le_trans hMyt634 (pow2Z_le_of_le (by omega)))
                    (by rw [hyV, htV]; exact ldl_yt_prod_abs (R := Rg) hθB iFin)
                    (by rw [hyV, htV, ← hytStep]
                        exact ldl_yt_partial_abs (R := Rg) hθB (i.toNat + 1))
                    hYtP hytU
                  have hTtT := iv_signed_up_step httF htF htF hrPtt hrTt hiLt P.hn.2 hMttNN
                    (Rat.le_trans hMtt848 (pow2Z_le_of_le (by omega)))
                    (by rw [htV]; exact ldl_tt_prod_abs (R := Rg) hθB iFin)
                    (by rw [htV, show θ iFin * θ iFin = ratSq (θ iFin) from rfl, ← httStep]
                        exact ldl_tt_partial_abs (R := Rg) hθB (i.toNat + 1))
                    httL hTtP
                  rw [hytStep, httStep, ← hyV, ← htV]
                  exact ⟨hYtT.2.2.1, hTtT.2.2.2⟩
            all_goals
              tactic =>
                apply hRetErr bwenErrDualNonfin
                · unfold LdlExpMem ivNInfBits bwenErrDualNonfin; framecalc
                · rintro ⟨_, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hRegOr, hθA⟩
                  have hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 := by
                    rcases hRegOr with ⟨hReg, _⟩ | ⟨hB, _⟩
                    · exact ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩
                    · exact hB
                  have hθB : ∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg := fun k => (hθA k).2
                  have hiLt : i.toNat < P.n := by omega
                  let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
                  have htE : thetaWs[i.toNat]'(by omega) = thetaWs.getD i.toNat 0#64 :=
                    getElem_eq_getD thetaWs 0#64 (by omega) rfl
                  have hyE : pb.yWs[i.toNat]'(by omega) = pb.yWs.getD i.toNat 0#64 :=
                    getElem_eq_getD pb.yWs 0#64 (by omega) rfl
                  have htF : f64IsFinite (thetaWs[i.toNat]'(by omega)) = true := by
                    rw [htE]; exact (hθA iFin).1
                  have htV : f64ValRat (thetaWs[i.toNat]'(by omega)) = θ iFin := by rw [htE]
                  have hyF : f64IsFinite (pb.yWs[i.toNat]'(by omega)) = true := by
                    rw [hyE]; exact (hyVal iFin).1
                  have hyV : f64ValRat (pb.yWs[i.toNat]'(by omega)) = P.y iFin := by
                    rw [hyE]; exact (hyVal iFin).2
                  have hytStep := rangeSum_step (Nat.zero_le _) hiLt (fun k => P.y k * θ k)
                  have httStep := rangeSum_step (Nat.zero_le _) hiLt (fun k => ratSq (θ k))
                  have hBds := l0_regime_pow2_bounds Rg hL0Val.2.2.1
                  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := by
                    rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr Rg.hDims.2.1
                  have hmrhNN := l0LeafMrHat_nonneg Rg
                  have hMytNN : 0 ≤ (P.n : Rat) * Rg.M_y * l0LeafMrHat Rg :=
                    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMy) hmrhNN
                  have hMyt634 : (P.n : Rat) * Rg.M_y * l0LeafMrHat Rg ≤ pow2Z 634 := by
                    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMy hnLe20
                      Rg.hNoOverflow.2.1 (c := 220) (by omega)
                    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMy) hmrhNN h1
                      hBds.2.2.2.1 (c := 634) (by omega)
                  have hMttNN : 0 ≤ (P.n : Rat) * ratSq (l0LeafMrHat Rg) :=
                    Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
                  have hMtt848 : (P.n : Rat) * ratSq (l0LeafMrHat Rg) ≤ pow2Z 848 := by
                    have h1 := pow2Z_mul_le hmrhNN hmrhNN hBds.2.2.2.1 hBds.2.2.2.1
                      (c := 828) (by omega)
                    exact pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hnLe20 h1
                      (c := 848) (by omega)
                  have ⟨hYtP, hTtP⟩ := hTight1 loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hθB
                  have hYtT := iv_signed_dn_step hytF hyF htF (by assumption) (by assumption)
                    hiLt P.hn.2 hMytNN (Rat.le_trans hMyt634 (pow2Z_le_of_le (by omega)))
                    (by rw [hyV, htV]; exact ldl_yt_prod_abs (R := Rg) hθB iFin)
                    (by rw [hyV, htV, ← hytStep]
                        exact ldl_yt_partial_abs (R := Rg) hθB (i.toNat + 1))
                    hYtP hytU
                  have hTtT := iv_signed_up_step httF htF htF (by assumption) (by assumption)
                    hiLt P.hn.2 hMttNN (Rat.le_trans hMtt848 (pow2Z_le_of_le (by omega)))
                    (by rw [htV]; exact ldl_tt_prod_abs (R := Rg) hθB iFin)
                    (by rw [htV, show θ iFin * θ iFin = ratSq (θ iFin) from rfl, ← httStep]
                        exact ldl_tt_partial_abs (R := Rg) hθB (i.toNat + 1))
                    httL hTtP
                  first
                  | exact ((f64IsFinite_iff_expMask _).mp hYtT.1) (by assumption)
                  | exact ((f64IsFinite_iff_expMask _).mp hTtT.1) (by assumption)
                  | exact ((f64IsFinite_iff_expMask _).mp hYtT.2.1) (by assumption)
                  | exact ((f64IsFinite_iff_expMask _).mp hTtT.2.1) (by assumption)
          · -- `i < n` & `!iv_is_finite(ti)` -> error (contradicts regime!)
            tactic =>
              apply hRetErr bwenErrDualNonfin
              · unfold LdlExpMem ivNInfBits bwenErrDualNonfin; framecalc
              · rintro ⟨_, _, _, _, _, _, _, _, _, hθA⟩
                have hiLt : i.toNat < P.n := by omega
                have htE : thetaWs[i.toNat]'(by omega) = thetaWs.getD i.toNat 0#64 :=
                  getElem_eq_getD thetaWs 0#64 (by omega) rfl
                have hfin := (f64IsFinite_iff_expMask _).mp (hθA ⟨i.toNat, hiLt⟩).1
                rw [← htE] at hfin; exact hfin (by assumption)
          · -- Exit Loop 1 (`i = n`): `half_tt_hi`, `dual_fit_lo` -> dispatch to `ldl_coord_loop_wp`
            fcall hUp; fsteps_nogrp; fcall hDn; fsteps
            · -- Both `half_tt_hi` and `dual_fit_lo` finite -> call `ldl_coord_loop_wp`
              ftactic =>
                rename_i rHalf hrHalf hrDf hhalfF0
                have hiEq : i.toNat = P.n := by omega
                rw [hiEq, ldl_rangeSum_full] at hytU httL
                have hThetaFin : ∀ k : Fin P.n, f64IsFinite (thetaWs.getD k.val 0#64) = true :=
                  fun k => hThetaSoFar k (by omega)
                have hhF : f64IsFinite (ivNextUp rHalf) = true :=
                  (f64IsFinite_iff_expMask _).mpr hhalfF0
                have hdfF : f64IsFinite (ivNextDn r) = true :=
                  (f64IsFinite_iff_expMask _).mpr hc
                have hhGe := sound_nextUp_fmul LeafPrimalBound.f64IsFinite_half httF hrHalf hhF
                rw [f64ValRat_half] at hhGe
                have hdfLe := sound_nextDn_fsub hytF hhF hrDf hdfF
                exact ldl_coord_loop_wp hUp hDn hHalfConj rfl rfl hVal hL0Val
                  hlamLen hassLen hthetaLen hlamVal hThetaFin hdfF
                  (by unfold dot normSq; grind)
                  (fun loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hθB => by
                    have ⟨hYtP, hTtP⟩ := hTight1 loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hθB
                    rw [hiEq, ldl_rangeSum_full] at hYtP hTtP
                    have hFin := leaf_dual_fit_final_step hL0Val hBaseReg hθB hytF httF hrHalf hrDf
                      hYtP hytU httL hTtP
                    exact ⟨hFin.2.2.2.1, hFin.2.2.2.2⟩)
                  hmSaved hRetErr
                  (fun dLo m' hm' hdF hRhoPos hCert hTight hEmptyTight =>
                    hRetOk dLo m' hm' hdF hThetaFin hRhoPos hCert hTight hEmptyTight)
            -- 2 non-finite error branches (`!finite half_tt_hi` or `!finite dual_fit_lo`)
            all_goals
              tactic =>
                apply hRetErr bwenErrDualNonfin
                · unfold LdlExpMem ivNInfBits bwenErrDualNonfin; framecalc
                · rintro ⟨_, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hRegOr, hθA⟩
                  have hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 := by
                    rcases hRegOr with ⟨hReg, _⟩ | ⟨hB, _⟩
                    · exact ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩
                    · exact hB
                  have hθB : ∀ k : Fin P.n, (θ k).abs ≤ l0LeafMrHat Rg := fun k => (hθA k).2
                  have hiEq : i.toNat = P.n := by omega
                  rw [hiEq, ldl_rangeSum_full] at hytU httL
                  have ⟨hYtP, hTtP⟩ := hTight1 loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hθB
                  rw [hiEq, ldl_rangeSum_full] at hYtP hTtP
                  have hFin := leaf_dual_fit_final_step hL0Val hBaseReg hθB hytF httF
                    (by assumption) (by assumption) hYtP hytU httL hTtP
                  first
                  | exact ((f64IsFinite_iff_expMask _).mp hFin.1) (by assumption)
                  | exact ((f64IsFinite_iff_expMask _).mp hFin.2.1) (by assumption)

#assert_std3 bwen_l0_vsolv_leaf_dual_lower_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafDualWp
