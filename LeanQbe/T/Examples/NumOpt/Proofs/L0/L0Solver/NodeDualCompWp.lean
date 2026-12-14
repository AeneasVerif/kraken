/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.RelaxedComplete
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.NodeDualCompWp`: Leaf Tightness WP for `bwen_l0_vsolv_node_dual_lower`

Verifies `bwen_l0_vsolv_node_dual_lower` against `bwenL0VsolvNodeDualLowerCompSpec` (`<= std3`,
zero `maxHeartbeats`, zero `sorry`, zero `ac_rfl`): at any leaf (`∀ j, assign j ≠ .undec`) under
`L0BoxBaseRegime` + `Rg.RhoWellSeparated` (including `∀ j, P.rho j = 0`!), proves unconditional
`ok = true`, `|D_lo| ≤ pow2Z 1018`, `L0NodeDualCert`, and
`Pl0.nodeDualObj a θ - l0NodeDualFpErr Rg M_lam0 ≤ D_lo`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.NodeDualCompWp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Memory Framing & Pure Helpers -/

private theorem bwenCertOutMem_split_tmp_c (p : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp), array64_split_add p _ 4 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆
        (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  rw [show p + 32#64 + 8#64 = p + 40#64 by wnf_omega, sep_emp]
  fperm

private theorem array64_col_extract_c {pX : BitVec 64} {xWs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xWs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (hn : n ≤ bwenMaxDim) (hp : p ≤ l0VsolvMaxP) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (array64 pX xWs ⋆ R) m) :
    ∃ Rcol, (array64 (pX + jBV * nBV * 8#64)
      ((xWs.drop (jBV.toNat * n)).take n) ⋆ Rcol) m := by
  have hjn_le : jBV.toNat * n ≤ xWs.length := by
    rw [hlen, Nat.mul_comm]; exact Nat.mul_le_mul_left n (Nat.le_of_lt hj)
  have hjn_n_le : jBV.toNat * n + n ≤ xWs.length := by
    rw [hlen, show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul jBV.toNat n).symm,
      Nat.mul_comm n p]
    exact Nat.mul_le_mul_right n hj
  have haddr : pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = pX + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold bwenMaxDim at hn; unfold l0VsolvMaxP at hp
    have hjn_lt : jBV.toNat * n < 2 ^ 35 := by
      have := Nat.mul_le_mul (show jBV.toNat ≤ 4096 by omega) hn; omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at pX xWs (jBV.toNat * n) hjn_le] at hm
  rw [array64_split_at (pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
    (xWs.drop (jBV.toNat * n)) n (by simp; omega)] at hm
  rw [haddr] at hm
  exact ⟨array64 pX (xWs.take (jBV.toNat * n)) ⋆
    array64 (pX + jBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
      ((xWs.drop (jBV.toNat * n)).drop n) ⋆ R, sep_cast hm (by fperm)⟩

private theorem col_take_len_c {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]; omega

private theorem dot_eq_prob_y_c {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i)
    {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]

private theorem normSq_congr_dim_c {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl

private theorem dot_col_eq_xtVec_c {P : UnifiedProb} {xWs thetaWs : List (BitVec 64)}
    {j : Fin P.p} {n' : Nat} (heq : n' = P.n)
    (hx : ∀ i : Fin P.n, f64ValRat (xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j) :
    dot (fun i : Fin n' => f64ValRat (((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
    P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) j := by
  subst heq; unfold dot UnifiedProb.xtVec UnifiedProb.col
  refine finSum_congr fun i => ?_; dsimp only
  have hget : ((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64 =
      xWs.getD (j.val * P.n + i.val) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      i.isLt, ↓reduceIte]
  rw [hget, hx i]

private theorem rangeSum_full_c {p : Nat} (f : Fin p → Rat) : rangeSum 0 p f = finSum f := by
  unfold rangeSum; exact finSum_congr fun k => by
    have hk : 0 ≤ k.val ∧ k.val < p := ⟨Nat.zero_le _, k.isLt⟩; simp [hk]

private theorem ndl_dot_err_le_dual_v {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    32 * (n : Rat) * u64 * ((n : Rat) * R.M_X * R.M_rHat) + 32 * (n : Rat) * eta64 ≤
      R.δ_dual_v := by
  unfold BwenBoxRegime.δ_dual_v
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
    (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)
  have h2 := Rat.mul_nonneg h1 (Rat.mul_nonneg R.hMX R.M_rHat_nonneg)
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg h1
    (by have := R.hMX; have := R.M_rHat_nonneg; grind : 0 ≤ R.M_X + R.M_rHat + 1))
    (Rat.le_of_lt (pow2Z_pos (-537)))
  have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
  grind

private def NdlCompMem (probPtr lam0Ptr assignPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (lam0Ws thetaWs : List (BitVec 64)) (assignBs : List (BitVec 8))
    (outS : BwenCertOutStruct) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
    array64 thetaPtr thetaWs ⋆
    array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
      outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
    Rrest

private c0_subexpr! ndlCompLoopSub from bwen_l0_vsolv_node_dual_lower_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_call "iv_dot_f64", callSkip 1,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_call "f64_mul_hi", callSkip 1,
   to_call "f64_sub_lo", callSkip 1, to_jnz 1, jnzT]

private theorem ndl_cert_final_le {fit dfLo flLo flSum baseLo cjSum cjHi dLo : Rat}
    (hdfUb : dfLo ≤ fit) (hflHi : flLo ≤ flSum) (hcjS : cjSum ≤ cjHi)
    (hbaseLe : baseLo ≤ dfLo + flLo) (hdLoLe : dLo ≤ baseLo - cjHi) :
    dLo ≤ fit + flSum - cjSum := by grind

private theorem ndl_fixed0_step_bounds {j : Nat} {sF sC flLo cjHi e1 e2 : Rat}
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (h1 : sF - (j : Rat) * e1 ≤ flLo) (h2 : cjHi ≤ sC + (j : Rat) * e2) :
    sF + 0 - ((j + 1 : Nat) : Rat) * e1 ≤ flLo ∧
    cjHi ≤ sC + 0 + ((j + 1 : Nat) : Rat) * e2 := by
  have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  rw [hcast]; grind

private theorem ndl_xt_abs_c {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ Rg.M_rHat) (j : Fin P.p) :
    (P.xtVec θ j).abs ≤ Rg.M_dual_v := by
  unfold UnifiedProb.xtVec dot UnifiedProb.col BwenBoxRegime.M_dual_v
  have hl1 := finSum_abs_le_l1 (fun i : Fin P.n => P.X i j * θ i)
  unfold l1Norm at hl1; refine Rat.le_trans hl1 ?_
  have hc : (P.n : Rat) * Rg.M_X * Rg.M_rHat = (P.n : Rat) * (Rg.M_X * Rg.M_rHat) := by grind
  rw [hc, ← finSum_const (n := P.n)]
  refine finSum_le fun i => ?_; rw [rat_abs_mul]
  exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j) (hθ i)

private theorem ndl_fixed0_step_all {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0ValidProb P lam0} {hlo : ∀ j, P.lo j = some (loVal j)}
    {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hMl0 : 0 ≤ M_lam0) {a : Fin P.p → NodeState} {θ : RVec P.n} {C : Fin P.p → Rat}
    {j : Nat} (hjLt : j < P.p) (ha0 : a ⟨j, hjLt⟩ = .fixed0)
    {flLo cjHi : Rat}
    (hCjSound : rangeSum 0 j (fun k : Fin P.p =>
      match a k with | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k)) ≤ cjHi)
    (hFlLo : rangeSum 0 j (fun k => if a k = .fixed1 then lam0 k else 0) -
      (j : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) ≤ flLo)
    (hFlHi : flLo ≤ rangeSum 0 j (fun k => if a k = .fixed1 then lam0 k else 0))
    (hCjLo : rangeSum 0 j (fun k =>
      (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).conjCoord k
        ((leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).xtVec θ k)) ≤ cjHi)
    (hCjUb : cjHi ≤ rangeSum 0 j (fun k =>
      (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).conjCoord k
        ((leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).xtVec θ k)) +
      (j : Rat) * ((3 / 2) * Rg.δ_conj + 16 * u64 * Rg.M_conj + 16 * eta64)) :
    let B_a := leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a
    rangeSum 0 (j + 1) (fun k : Fin P.p =>
      match a k with | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k)) ≤ cjHi ∧
    rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then lam0 k else 0) -
      ((j + 1 : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) ≤ flLo ∧
    flLo ≤ rangeSum 0 (j + 1) (fun k => if a k = .fixed1 then lam0 k else 0) ∧
    rangeSum 0 (j + 1) (fun k => B_a.conjCoord k (B_a.xtVec θ k)) ≤ cjHi ∧
    cjHi ≤ rangeSum 0 (j + 1) (fun k => B_a.conjCoord k (B_a.xtVec θ k)) +
      ((j + 1 : Nat) : Rat) * ((3 / 2) * Rg.δ_conj + 16 * u64 * Rg.M_conj + 16 * eta64) := by
  intro B_a
  have hcc0 : B_a.conjCoord ⟨j, hjLt⟩ (B_a.xtVec θ ⟨j, hjLt⟩) = 0 := by
    obtain ⟨z, hz, hv⟩ := B_a.conjCoord_attained ⟨j, hjLt⟩ (B_a.xtVec θ ⟨j, hjLt⟩)
    dsimp only [B_a, leafBwenProb] at hz; simp only [ha0, ↓reduceIte] at hz
    rw [hv, show z = 0 by grind]; unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq
    simp; grind
  have hS1 := rangeSum_step (Nat.zero_le _) hjLt (fun k => match a k with
    | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k))
  have hS2 := rangeSum_step (Nat.zero_le _) hjLt (fun k => if a k = .fixed1 then lam0 k else 0)
  have hS3 := rangeSum_step (Nat.zero_le _) hjLt (fun k => B_a.conjCoord k (B_a.xtVec θ k))
  have hErr1NN : 0 ≤ 8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMl0)
    have := eta64_pos; grind
  have hErr2NN : 0 ≤ (3 / 2) * Rg.δ_conj + 16 * u64 * Rg.M_conj + 16 * eta64 := by
    have := Rg.δ_conj_nonneg
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 16 * u64) Rg.M_conj_nonneg
    have := eta64_pos; grind
  have ⟨hF0Lo, hF0Ub⟩ := ndl_fixed0_step_bounds hErr1NN hErr2NN hFlLo hCjUb
  refine ⟨by rw [hS1, ha0]; grind,
    by rw [hS2, ha0]; simp only [reduceCtorEq, ↓reduceIte]; exact hF0Lo,
    by rw [hS2, ha0]; simp only [reduceCtorEq, ↓reduceIte]; grind,
    by rw [hS3, hcc0]; grind,
    by rw [hS3, hcc0]; exact hF0Ub⟩

/-! ## 2. Phase 2 Loop Completeness (`ndl_loop_comp_wp`, `<= std3`) -/

private theorem ndl_loop_comp_wp (Γ : Env)
    (hAddLoC : Γ.Has "f64_add_lo" f64AddLoCompSpec)
    (hAddHiC : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLoC : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hDotC : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hCoordC : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPCompSpec)
    {probPtr lam0Ptr assignPtr thetaPtr outPtr nBV pBV dualFitLo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0ValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws thetaWs : List (BitVec 64)} {assignBs : List (BitVec 8)}
    {out2 : BwenCertOutStruct} {R Rrest : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P)
    (hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hRhoSep : Rg.RhoWellSeparated)
    (hlamLen : lam0Ws.length = P.p) (hassLen : P.p ≤ assignBs.length)
    (hthetaLen : thetaWs.length = P.n)
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hThetaOk : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ Rg.M_rHat)
    (hdfF : f64IsFinite dualFitLo = true)
    (hdfUb : f64ValRat dualFitLo ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)))
    (hdfLo :
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      80 * ((P.n : Rat) + 1) * u64 * Rg.M_dfit - 80 * ((P.n : Rat) + 1) * eta64 ≤
      f64ValRat dualFitLo)
    (hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * Rg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64)
    (hProbEq : ∀ (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      NdlCompMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs outS Rrest m0)
    (hm2Exp : NdlCompMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs
      out2 Rrest m2)
    (hQ : ∀ (out' : BwenCertOutStruct) (m' : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out' ⋆ R) m' →
      f64IsFinite out'.D_lo = true → (f64ValRat out'.D_lo).abs ≤ pow2Z 1018 →
      (let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
       let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
       L0NodeDualCert P lam0 (decodeAssign P.p assignBs) θ (f64ValRat out'.D_lo) ∧
       Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0NodeDualFpErr Rg M_lam0 ≤
         f64ValRat out'.D_lo) →
      Q (true, ()) m') :
    wp Γ Q X
      (ndlCompLoopSub probPtr lam0Ptr assignPtr thetaPtr outPtr nBV pBV dualFitLo) m2 := by
  subst hnBV; subst hpBV
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let a := decodeAssign P.p assignBs
  let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0VsolvMaxP := hl0.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j :=
    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMr422 := regime_M_rHat_le_422 Rg
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 Rg.hDims.2.1
  have hDotBd : (P.n : Rat) * Rg.M_X * Rg.M_rHat ≤ pow2Z 870 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMX hn20 Rg.hNoOverflow.1 (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) Rg.M_rHat_nonneg h1 hMr422
      (c := 870) (by omega)
  unfold ndlCompLoopSub
  refine wp_loop_inv (ts := [f64, f64, i64])
    (fun (flLo, cjHi, j, ()) mL =>
      j.toNat ≤ P.p ∧ f64IsFinite flLo = true ∧ f64IsFinite cjHi = true ∧
      (∃ outL : BwenCertOutStruct,
        NdlCompMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
          assignBs outL Rrest mL) ∧
      (∃ C : Fin P.p → Rat,
        (∀ k : Fin P.p, k.val < j.toNat → a k ≠ .fixed0 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            P.xtVec θ k * z ≤ P.penCoord k z + C k) ∧
        rangeSum 0 j.toNat (fun k : Fin P.p =>
          match a k with | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k)) ≤
          f64ValRat cjHi) ∧
      rangeSum 0 j.toNat (fun k : Fin P.p => if a k = .fixed1 then lam0 k else 0) -
        (j.toNat : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo ∧
      f64ValRat flLo ≤ rangeSum 0 j.toNat (fun k => if a k = .fixed1 then lam0 k else 0) ∧
      rangeSum 0 j.toNat (fun k => B_a.conjCoord k (B_a.xtVec θ k)) ≤ f64ValRat cjHi ∧
      f64ValRat cjHi ≤ rangeSum 0 j.toNat (fun k => B_a.conjCoord k (B_a.xtVec θ k)) +
        (j.toNat : Rat) * ((3 / 2) * Rg.δ_conj + 16 * u64 * Rg.M_conj + 16 * eta64))
    (fun (_, _, j, ()) _ => P.p - j.toNat)
    (fun Jt hJt => ?_) (fun Jt (flLo, cjHi, j, ()) mL hinvL ihL => ?_)
  · sym =>
      fsteps
      tactic =>
        have h0n : (0 : BitVec 64).toNat = 0 := rfl
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        have hrs0 : ∀ f : Fin P.p → Rat, rangeSum 0 0 f = 0 := fun _ => by
          unfold rangeSum
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
        refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero, ⟨out2, hm2Exp⟩,
          ⟨fun _ => 0, fun _ h => by simp at h, by rw [h0n, hz0, hrs0]; exact Rat.le_refl⟩,
          by rw [h0n, hz0, hrs0]; grind,
          by rw [h0n, hz0, hrs0]; exact Rat.le_refl,
          by rw [h0n, hz0, hrs0]; exact Rat.le_refl,
          by rw [h0n, hz0, hrs0]; grind⟩
  · rcases hinvL with ⟨hjLe, hFlF, hCjF, ⟨outL, hmL⟩, ⟨C, hC, hCjSound⟩,
      hFlLo, hFlHi, hCjLo, hCjUb⟩
    unfold NdlCompMem at hmL
    sym =>
      fsteps_nogrp
      · -- `j < p`
        fstep
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
          let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
          have hJloop : ∀ (flN cjN : BitVec 64) (outN : BwenCertOutStruct)
              (C' : Fin P.p → Rat) (mN : Mem 64),
              f64IsFinite flN = true → f64IsFinite cjN = true →
              NdlCompMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
                assignBs outN Rrest mN →
              (∀ k : Fin P.p, k.val < j.toNat + 1 → a k ≠ .fixed0 →
                ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                  P.xtVec θ k * z ≤ P.penCoord k z + C' k) →
              rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                match a k with
                | .fixed0 => 0 | .fixed1 => C' k | .undec => max 0 (C' k - lam0 k)) ≤
                f64ValRat cjN →
              rangeSum 0 (j.toNat + 1) (fun k => if a k = .fixed1 then lam0 k else 0) -
                ((j.toNat + 1 : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) ≤
                f64ValRat flN →
              f64ValRat flN ≤
                rangeSum 0 (j.toNat + 1) (fun k => if a k = .fixed1 then lam0 k else 0) →
              rangeSum 0 (j.toNat + 1) (fun k => B_a.conjCoord k (B_a.xtVec θ k)) ≤ f64ValRat cjN →
              f64ValRat cjN ≤
                rangeSum 0 (j.toNat + 1) (fun k => B_a.conjCoord k (B_a.xtVec θ k)) +
                  ((j.toNat + 1 : Nat) : Rat) *
                    ((3 / 2) * Rg.δ_conj + 16 * u64 * Rg.M_conj + 16 * eta64) →
              J (flN, cjN, ()) mN := by
            intro flN cjN outN C' mN hFN hCN hmN hC' hCjS' hFlL' hFlH' hCjL' hCjU'
            apply hJ (flN, cjN, ()) mN
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic =>
                  rw [hj1]
                  exact ⟨by omega, hFN, hCN, ⟨outN, hmN⟩, ⟨C', hC', hCjS'⟩,
                    hFlL', hFlH', hCjL', hCjU'⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `st != L0_VSOLV_FIXED0` -> must be `st == L0_VSOLV_FIXED1` (since leaf!)
              ftactic =>
                have hstE : assignBs[j.toNat]'(by omega) = assignBs.getD j.toNat 0#8 :=
                  getElem_eq_getD assignBs 0#8 (by omega) rfl
                have hstNe1 : assignBs[j.toNat]'(by omega) ≠ 1#8 := by
                  have hne32 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) ≠ 1#32 :=
                    by assumption
                  intro h1; apply hne32; rw [h1]; decide
                have ha1 : a jFin = .fixed1 := by
                  cases ha : a jFin with
                  | fixed1 => rfl
                  | undec => exact absurd ha (hLeaf jFin)
                  | fixed0 =>
                    unfold a decodeAssign decodeNodeState at ha
                    rw [← hstE] at ha
                    by_cases h1 : assignBs[j.toNat]'(by omega) = 1#8
                    · exact absurd h1 hstNe1
                    · simp only [h1, ↓reduceIte] at ha; split at ha <;> cases ha
                have hstEq2 : assignBs[j.toNat]'(by omega) = 2#8 := by
                  unfold a decodeAssign decodeNodeState at ha1
                  rw [← hstE] at ha1; simp only [hstNe1, ↓reduceIte] at ha1
                  split at ha1
                  · assumption
                  · cases ha1
                have hmDotJ :
                    (cell64 (outPtr + 32#64) outL.tmp_lo ⋆
                     cell64 (outPtr + 40#64) outL.tmp_hi ⋆
                     (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                      (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                       array64 (outPtr + 48#64)
                         [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R)) mL := by
                  have h1 := (hProbEq outL mL).mpr hmL
                  rw [bwenCertOutMem_split_tmp_c] at h1
                  exact sep_cast h1 (by fperm)
                have hColT : ∀ mR,
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                      (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                       array64 (outPtr + 48#64)
                         [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R) mR →
                    (∃ Ra, (array64 (ps.pX + j * ps.n * 8#64)
                      ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) mR) ∧
                    (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := by
                  intro mR hmR
                  refine ⟨?_, ⟨ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      array (t := i8) assignPtr assignBs ⋆
                      (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                       array64 (outPtr + 48#64)
                         [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R,
                    sep_cast hmR (by fperm)⟩⟩
                  unfold ProbMem at hmR
                  exact array64_col_extract_c hXLen hjLt hPn hPnMax hPpMax _
                    (sep_cast hmR (by fperm))
                refine head_wp_call
                  (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                    outPtr + 32#64, outPtr + 40#64, ())) rfl
                  (hDotC (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                    outPtr + 32#64, outPtr + 40#64, ()) mL _ X
                    ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs, outL.tmp_lo, outL.tmp_hi,
                      _, Rg.M_X, Rg.M_rHat, hmDotJ, hColT,
                      by rw [col_take_len_c hXLen hjLt, hPn], by omega,
                      by rw [hPn]; exact P.hn.1, by rw [hPn]; exact P.hn.2,
                      Rg.hMX, Rg.M_rHat_nonneg, by rw [hPn]; exact hDotBd,
                      fun i => by
                        have hiLt : i.val < P.n := by omega
                        have hget : ((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64 =
                            pb.xWs.getD (j.toNat * P.n + i.val) 0#64 := by
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
                            List.getElem?_drop, hiLt, ↓reduceIte]
                        rw [hget]
                        exact ⟨(hXVal ⟨i.val, hiLt⟩ jFin).1,
                          (hXVal ⟨i.val, hiLt⟩ jFin).2.symm ▸ Rg.hX ⟨i.val, hiLt⟩ jFin,
                          (hThetaOk ⟨i.val, hiLt⟩).1, (hThetaOk ⟨i.val, hiLt⟩).2⟩,
                      fun vLo vHi mD hmD hvLoF hvHiF hvLoGe hvLoLe hvHiGe hvHiLe => ?_⟩)
                let outD : BwenCertOutStruct := { outL with tmp_lo := vLo, tmp_hi := vHi }
                have hmDExp := (hProbEq outD mD).mp (by
                  rw [bwenCertOutMem_split_tmp_c]; exact sep_cast hmD (by fperm))
                clear hmD
                have hDotEq := dot_col_eq_xtVec_c (P := P) (thetaWs := thetaWs) (j := jFin) hPn
                  (fun i => (hXVal i jFin).2)
                rw [hDotEq] at hvLoGe hvLoLe hvHiGe hvHiLe
                have hWidth : f64ValRat vHi - f64ValRat vLo ≤ 2 * Rg.δ_dual_v := by
                  have hle := ndl_dot_err_le_dual_v Rg; rw [hPn] at hvLoGe hvHiLe; grind
                have hXtAbs : (P.xtVec θ jFin).abs ≤ Rg.M_dual_v :=
                  ndl_xt_abs_c Rg (fun i => (hThetaOk i).2) jFin
                unfold NdlCompMem at hmDExp
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (probPtr, j, vLo, vHi, ())) rfl
                      (hCoordC (probPtr, j, vLo, vHi, ()) mD _ X
                        ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Rg, hjLt, P.xtVec θ jFin,
                          array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outD ⋆ R,
                          sep_cast ((hProbEq outD mD).mpr hmDExp) (by fperm),
                          hVal, hRhoSep, hvLoF, hvHiF, hXtAbs,
                          hvLoLe, hvHiGe, hWidth, fun cj hcjF hcjSound hcjLo hcjUb => ?_⟩)
                    sym =>
                      fsteps_nogrp
                      · -- finite `cj`: step into `Expr.group` for `if (st == FIXED1) ... else ...`
                        fstep
                        ftactic =>
                          have hJfin : ∀ (flN cjN : BitVec 64) (C' : Fin P.p → Rat),
                              f64IsFinite flN = true → f64IsFinite cjN = true →
                              (∀ k : Fin P.p, k.val < j.toNat + 1 → a k ≠ .fixed0 →
                                ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                                  P.xtVec θ k * z ≤ P.penCoord k z + C' k) →
                              rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                                match a k with
                                | .fixed0 => 0
                                | .fixed1 => C' k
                                | .undec => max 0 (C' k - lam0 k)) ≤ f64ValRat cjN →
                              rangeSum 0 (j.toNat + 1)
                                (fun k => if a k = .fixed1 then lam0 k else 0) -
                                ((j.toNat + 1 : Nat) : Rat) *
                                  (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) ≤
                                f64ValRat flN →
                              f64ValRat flN ≤
                                rangeSum 0 (j.toNat + 1)
                                  (fun k => if a k = .fixed1 then lam0 k else 0) →
                              rangeSum 0 (j.toNat + 1)
                                (fun k => B_a.conjCoord k (B_a.xtVec θ k)) ≤ f64ValRat cjN →
                              f64ValRat cjN ≤
                                rangeSum 0 (j.toNat + 1)
                                  (fun k => B_a.conjCoord k (B_a.xtVec θ k)) +
                                  ((j.toNat + 1 : Nat) : Rat) *
                                    ((3 / 2) * Rg.δ_conj + 16 * u64 * Rg.M_conj + 16 * eta64) →
                              J (flN, cjN, ()) mD := by
                            intro flN cjN C' hflNF hcjNF hC' hCjS' hFlL' hFlH' hCjL' hCjU'
                            apply hJ (flN, cjN, ()) mD
                            sym =>
                              fsteps_nogrp
                              fstep
                              ftactic =>
                                clear hJ
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      exact hJloop flN cjN outD C' mD hflNF hcjNF hmDExp
                                        hC' hCjS' hFlL' hFlH' hCjL' hCjU'
                                  all_goals
                                    tactic =>
                                      first
                                      | exact False.elim
                                          ((f64IsFinite_iff_expMask _).mp hcjNF (by assumption))
                                      | exact False.elim
                                          ((f64IsFinite_iff_expMask _).mp hflNF (by assumption))
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            · -- `st == L0_VSOLV_FIXED1`
                              ftactic =>
                                have hlamE : lam0Ws[j.toNat]'(by omega) =
                                    lam0Ws.getD j.toNat 0#64 :=
                                  getElem_eq_getD lam0Ws 0#64 (by omega) rfl
                                have hlamF : f64IsFinite (lam0Ws[j.toNat]'(by omega)) = true := by
                                  rw [hlamE]; exact (hlamVal jFin).1
                                have hlamV : f64ValRat (lam0Ws[j.toNat]'(by omega)) = lam0 jFin :=
                                  by rw [hlamE]; exact (hlamVal jFin).2
                                have hLamStep := l0_node_dual_lam0_step hPpMax hjLt hBaseReg.1
                                  hBaseReg.2.1 (fun q => (hl0.2.2.2 q).2.2) hBaseReg.2.2 ha1
                                  hFlLo hFlHi
                                have hccEq : B_a.conjCoord jFin (B_a.xtVec θ jFin) =
                                    (P.toBwenProblem loVal hiVal hlo hhi hcurv).conjCoord jFin
                                      (P.xtVec θ jFin) := by
                                  have hxt : B_a.xtVec θ jFin = P.xtVec θ jFin := rfl
                                  rw [hxt]; unfold BwenProblem.conjCoord BwenProblem.penCoord
                                  dsimp only [B_a, leafBwenProb, Pl0, toL0BwenProb]
                                  simp only [ha1, reduceCtorEq, ↓reduceIte]
                                have hCjStep := grpComp_sum_step R_a hjLt
                                  (fun i => (hThetaOk i).2) hCjLo hCjUb
                                  (by rw [hccEq]; exact hcjLo) (by rw [hccEq]; exact hcjUb)
                                refine head_wp_call
                                  (vs := (flLo, lam0Ws[j.toNat]'(by omega), ())) rfl
                                  (hAddLoC (flLo, lam0Ws[j.toNat]'(by omega), ()) mD _ X
                                    ⟨hFlF, hlamF, by rw [hlamV]; exact hLamStep.1,
                                      fun flN hflNF hflNGe hflNLe => ?_⟩)
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine head_wp_call (vs := (cjHi, cj, ())) rfl
                                      (hAddHiC (cjHi, cj, ()) mD _ X
                                        ⟨hCjF, hcjF, hCjStep.1,
                                          fun cjN hcjNF hcjNGe hcjNLe => ?_⟩)
                                    sym =>
                                      fsteps_nogrp
                                      tactic =>
                                        have ⟨hFlNL, hFlNH⟩ := hLamStep.2 flN
                                          (by rwa [hlamV] at hflNGe) (by rwa [hlamV] at hflNLe)
                                        have ⟨hCjNL, hCjNH⟩ := hCjStep.2 cjN hcjNGe hcjNLe
                                        let C' : Fin P.p → Rat :=
                                          fun k => if k = jFin then f64ValRat cj else C k
                                        have hStepS := rangeSum_step (Nat.zero_le _) hjLt
                                          (fun k : Fin P.p => match a k with
                                            | .fixed0 => 0
                                            | .fixed1 => C' k
                                            | .undec => max 0 (C' k - lam0 k))
                                        have hCongr : rangeSum 0 j.toNat (fun k : Fin P.p =>
                                            match a k with
                                            | .fixed0 => 0
                                            | .fixed1 => C' k
                                            | .undec => max 0 (C' k - lam0 k)) =
                                          rangeSum 0 j.toNat (fun k : Fin P.p =>
                                            match a k with
                                            | .fixed0 => 0
                                            | .fixed1 => C k
                                            | .undec => max 0 (C k - lam0 k)) := by
                                          unfold rangeSum; refine finSum_congr fun k => ?_
                                          by_cases hk : k.val < j.toNat
                                          · simp only [Nat.zero_le, hk, and_self, ↓reduceIte]
                                            have hne : k ≠ jFin := fun h => by
                                              have := congrArg Fin.val h
                                              dsimp only [jFin] at this; omega
                                            dsimp only [C']; simp [hne]
                                          · simp only [Nat.zero_le, hk, and_false, ↓reduceIte]
                                        refine hJfin flN cjN C' hflNF hcjNF
                                          (fun k hk hkne z hloZ hhiZ => ?_)
                                          (by
                                            rw [hStepS, hCongr, ha1]; dsimp only [C', jFin]
                                            simp only [↓reduceIte]; grind)
                                          hFlNL hFlNH hCjNL hCjNH
                                        by_cases hkj : k = jFin
                                        · subst hkj; dsimp only [C']; simp only [↓reduceIte]
                                          exact hcjSound (P.xtVec θ jFin) z hvLoLe hvHiGe hloZ hhiZ
                                        · have hkl : k.val < j.toNat := by
                                            have : k.val ≠ j.toNat := fun hv => hkj (Fin.ext hv)
                                            omega
                                          dsimp only [C']; simp only [hkj, ↓reduceIte]
                                          exact hC k hkl hkne z hloZ hhiZ
                      · -- `!iv_is_finite(cj)` -> impossible!
                        tactic =>
                          exact absurd ((f64IsFinite_iff_expMask _).mp hcjF (by assumption)) id
            · -- `st == L0_VSOLV_FIXED0`: skip coordinate!
              tactic =>
                have hstE : assignBs[j.toNat]'(by omega) = assignBs.getD j.toNat 0#8 :=
                  getElem_eq_getD assignBs 0#8 (by omega) rfl
                have hst1 : assignBs[j.toNat]'(by omega) = 1#8 := by
                  have h32 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) = 1#32 :=
                    by assumption
                  wnf_omega
                have ha0 : a jFin = .fixed0 := by
                  unfold a decodeAssign decodeNodeState; rw [← hstE, hst1]; rfl
                have ⟨hA1, hA2, hA3, hA4, hA5⟩ := ndl_fixed0_step_all (hl0 := hl0) (Rg := Rg)
                  hBaseReg.1 hjLt ha0 hCjSound hFlLo hFlHi hCjLo hCjUb
                exact hJloop flLo cjHi outL C mL hFlF hCjF hmL
                  (fun k hk hkne z hloZ hhiZ => by
                    by_cases hkj : k = jFin
                    · subst hkj; exact absurd ha0 hkne
                    · exact hC k (by have : k.val ≠ j.toNat := fun hv => hkj (Fin.ext hv); omega)
                        hkne z hloZ hhiZ)
                  hA1 hA2 hA3 hA4 hA5
      · -- Exit loop (`j = p`): `base_lo = f64_add_lo(...)`, `D_lo = f64_sub_lo(...)`
        ftactic =>
          have hjEq : j.toNat = P.p := by omega
          rw [hjEq, rangeSum_full_c] at hFlLo hFlHi hCjLo hCjUb hCjSound
          have hFin := l0_node_dual_final_bounds hl0 hBaseReg hLeaf (fun i => (hThetaOk i).2)
            hdfUb hdfLo hdfAbs hFlLo hFlHi hCjLo hCjUb
          refine head_wp_call (vs := (dualFitLo, flLo, ())) rfl
            (hAddLoC (dualFitLo, flLo, ()) mL _ X
              ⟨hdfF, hFlF, hFin.1, fun baseLo hbaseF hbaseGe hbaseLe => ?_⟩)
          have hFin2 := hFin.2 baseLo hbaseGe hbaseLe
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (baseLo, cjHi, ())) rfl
                (hSubLoC (baseLo, cjHi, ()) mL _ X
                  ⟨hbaseF, hCjF, hFin2.1, fun dLo hdLoF hdLoGe hdLoLe => ?_⟩)
              have ⟨hDAbs, hDTight⟩ := hFin2.2 dLo hdLoGe hdLoLe
              sym =>
                fsteps_nogrp
                · tactic =>
                    let outOk : BwenCertOutStruct := { outL with D_lo := dLo }
                    have hCert : L0NodeDualCert P lam0 a θ (f64ValRat dLo) :=
                      ⟨C, fun k hkne z hloZ hhiZ => hC k (by omega) hkne z hloZ hhiZ,
                        ndl_cert_final_le hdfUb hFlHi hCjSound hbaseLe hdLoLe⟩
                    exact hQ outOk _ ((hProbEq outOk _).mpr (by unfold NdlCompMem; framecalc))
                      hdLoF hDAbs ⟨hCert, hDTight⟩
                · tactic =>
                    exact absurd ((f64IsFinite_iff_expMask _).mp hdLoF (by assumption)) id

/-! ## 3. Main Entry: `bwen_l0_vsolv_node_dual_lower_comp_wp` (`<= std3`) -/

public theorem bwen_l0_vsolv_node_dual_lower_comp_wp (Γ : Env)
    (hAddLoC : Γ.Has "f64_add_lo" f64AddLoCompSpec)
    (hAddHiC : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLoC : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHiC : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDotC : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hNormC : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64CompSpec)
    (hCoordC : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPCompSpec) :
    ∀ xs m Q X, bwenL0VsolvNodeDualLowerCompSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_node_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, assignPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
      lam0Ws, thetaWs, assignBs, out0, R, hm, hVal, hBaseReg, hRhoSep,
      hlamLen, hassLen, _hassLt, hthetaLen, hLeaf, hlamVal, hThetaOk, hQ⟩
  unfold Func.wp bwen_l0_vsolv_node_dual_lower_body
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYVal : ∀ i : Fin P.n,
      f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧
      f64ValRat (pb.yWs.getD i.val 0#64) = P.y i :=
    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Rrest : Mem 64 → Prop :=
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R
  have hProbEq : ∀ (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      NdlCompMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
        assignBs outS Rrest m0 := by
    intro outS m0
    unfold NdlCompMem ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
      BwenCertOutStruct.toWords
    dsimp only [Rrest]
    constructor <;> intro h <;> exact sep_cast h (by fperm)
  have hm0 := (hProbEq out0 mem).mp hm
  clear hm; unfold NdlCompMem at hm0
  have hMr422 := regime_M_rHat_le_422 Rg
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 Rg.hDims.2.1
  have hYDotBd : (P.n : Rat) * Rg.M_y * Rg.M_rHat ≤ pow2Z 870 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMy hn20 Rg.hNoOverflow.2.1 (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMy) Rg.M_rHat_nonneg h1 hMr422
      (c := 870) (by omega)
  have hNormBd : (P.n : Rat) * ratSq Rg.M_rHat ≤ pow2Z 870 := by
    have h1 := pow2Z_mul_le Rg.M_rHat_nonneg Rg.M_rHat_nonneg hMr422 hMr422 (c := 844) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hn20 h1 (c := 870) (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: verify finiteness of `theta[0..n)` (always succeeds!)
      refine wp_loop_inv_same (ts := [i64]) (fun (i, ()) => i.toNat ≤ P.n)
        (fun (i, ()) => P.n - i.toNat)
        (fun Jt hJt => ?_) (fun Jt (i, ()) hiLe ihT => ?_)
      · sym => fsteps; tactic => exact Nat.zero_le _
      · sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
              rw [hi1]; omega
          · tactic =>
              have hiLt : i.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
              rw [hi1]; omega
          · tactic =>
              have hiLt : i.toNat < P.n := by omega
              have htE : thetaWs[i.toNat]'(by omega) = thetaWs.getD i.toNat 0#64 :=
                getElem_eq_getD thetaWs 0#64 (by omega) rfl
              have hfin := (f64IsFinite_iff_expMask _).mp (hThetaOk ⟨i.toNat, hiLt⟩).1
              rw [← htE] at hfin; exact False.elim (hfin (by assumption))
          · ftactic =>
              have hmDot :
                  (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                     array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                     (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                      array64 (outPtr + 48#64)
                        [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R)) mem := by
                have hm := (hProbEq out0 mem).mpr hm0
                rw [bwenCertOutMem_split_tmp_c] at hm; exact sep_cast hm (by fperm)
              have hYT : ∀ mR,
                  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                    array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                    (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                     array64 (outPtr + 48#64)
                       [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R) mR →
                  (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧
                  (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := by
                intro mR hmR
                refine ⟨?_, ⟨_, sep_cast hmR (by fperm)⟩⟩
                unfold ProbMem at hmR; exact ⟨_, sep_cast hmR (by fperm)⟩
              refine head_wp_call
                (vs := (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                (hDotC (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
                  ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, _, Rg.M_y, Rg.M_rHat, hmDot, hYT,
                    by omega, by omega, by rw [hPn]; exact P.hn.1, by rw [hPn]; exact P.hn.2,
                    Rg.hMy, Rg.M_rHat_nonneg, by rw [hPn]; exact hYDotBd,
                    fun k => by
                      have hk : k.val < P.n := by omega
                      exact ⟨(hYVal ⟨k.val, hk⟩).1, (hYVal ⟨k.val, hk⟩).2.symm ▸ Rg.hy ⟨k.val, hk⟩,
                        (hThetaOk ⟨k.val, hk⟩).1, (hThetaOk ⟨k.val, hk⟩).2⟩,
                    fun lo1 hi1 m1 hm1 hlo1F _ hlo1Ge hlo1Le _ _ => ?_⟩)
              let out1 : BwenCertOutStruct := { out0 with tmp_lo := lo1, tmp_hi := hi1 }
              have hm1Exp := (hProbEq out1 m1).mp (by
                rw [bwenCertOutMem_split_tmp_c]; exact sep_cast hm1 (by fperm))
              clear hm1; unfold NdlCompMem at hm1Exp
              rw [dot_eq_prob_y_c (fun k => (hYVal k).2) hPn] at hlo1Ge hlo1Le
              rw [hPn] at hlo1Ge
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hmNorm :
                      (cell64 (outPtr + 32#64) out1.tmp_lo ⋆
                       cell64 (outPtr + 40#64) out1.tmp_hi ⋆
                       array64 thetaPtr thetaWs ⋆
                       (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                        array (t := i8) assignPtr assignBs ⋆
                        (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi] ⋆
                         array64 (outPtr + 48#64)
                           [out1.certified, out1.screenedCount, out1.errCode]) ⋆ R)) m1 := by
                    have hm1' := (hProbEq out1 m1).mpr hm1Exp
                    rw [bwenCertOutMem_split_tmp_c] at hm1'; exact sep_cast hm1' (by fperm)
                  refine head_wp_call
                    (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                    (hNormC (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
                      ⟨thetaWs, out1.tmp_lo, out1.tmp_hi, _, Rg.M_rHat, hmNorm,
                        by omega, by rw [hPn]; exact P.hn.1, by rw [hPn]; exact P.hn.2,
                        Rg.M_rHat_nonneg, by rw [hPn]; exact hNormBd,
                        fun k => by
                          have hk : k.val < P.n := by omega
                          exact hThetaOk ⟨k.val, hk⟩,
                        fun lo2 hi2 m2 hm2 _ hhi2F _ _ hhi2Ge hhi2Le => ?_⟩)
                  let out2 : BwenCertOutStruct := { out1 with tmp_lo := lo2, tmp_hi := hi2 }
                  have hm2Exp := (hProbEq out2 m2).mp (by
                    rw [bwenCertOutMem_split_tmp_c]; exact sep_cast hm2 (by fperm))
                  clear hm2; unfold NdlCompMem at hm2Exp
                  rw [normSq_congr_dim_c hPn thetaWs] at hhi2Ge hhi2Le
                  rw [hPn] at hhi2Le
                  have hFit := dualLowerComp_fit_ub Rg (tauHi := 0#64) (fun k => (hThetaOk k).2)
                    hlo1Ge hlo1Le hhi2Ge hhi2Le
                    (by rw [f64ValRat_zero]; exact Rat.le_refl)
                    (fun Bb hBb _ => by
                      rw [f64ValRat_zero]
                      have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 8 * u64) hBb
                      have := eta64_pos; grind)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hHalfF : f64IsFinite 0x3FE0000000000000#64 = true := by decide
                      refine head_wp_call (vs := (0x3FE0000000000000#64, hi2, ())) rfl
                        (hMulHiC (0x3FE0000000000000#64, hi2, ()) m2 _ X
                          ⟨hHalfF, hhi2F, by rw [f64ValRat_half]; exact hFit.2.1,
                            fun halfTt hhtF hhtGe hhtLe => ?_⟩)
                      rw [f64ValRat_half] at hhtGe hhtLe
                      have hFit2 := hFit.2.2 halfTt hhtGe hhtLe
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine head_wp_call (vs := (lo1, halfTt, ())) rfl
                            (hSubLoC (lo1, halfTt, ()) m2 _ X
                              ⟨hlo1F, hhtF, hFit2.1, fun dualFitLo hdfF hdfGe hdfLe => ?_⟩)
                          have ⟨hdfUb, hdfLo, hdfAbs⟩ := hFit2.2 dualFitLo hdfGe hdfLe
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact ndl_loop_comp_wp Γ hAddLoC hAddHiC hSubLoC hDotC hCoordC
                                  rfl rfl hVal hBaseReg hRhoSep hlamLen hassLen hthetaLen hLeaf
                                  hlamVal hThetaOk hdfF hdfUb hdfLo hdfAbs hProbEq hm2Exp hQ
                            · tactic =>
                                have hf := (f64IsFinite_iff_expMask _).mp hdfF
                                exact absurd (hf (by assumption)) id

#assert_std3 bwen_l0_vsolv_node_dual_lower_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.NodeDualCompWp
