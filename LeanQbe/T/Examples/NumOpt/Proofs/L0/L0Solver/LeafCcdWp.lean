/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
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
# `NumOpt.Proofs.L0Solver.LeafCcdWp`: WP Proofs for `refresh_res` & `leaf_ccd`

Verifies functions 10 & 11 of `bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`):
1. `bwen_l0_vsolv_refresh_res_wp` against `bwenL0VsolvRefreshResSpec`: exact non-FMA row residual
   refresh achieving `|r_out[i] - B.res β i| ≤ l0LeafDeltaR0 Rg`.
2. `bwen_l0_vsolv_leaf_ccd_wp` against `bwenL0VsolvLeafCcdSpec`: strongly-convex leaf CCD on fixed
   support `S = {j : assign[j] != FIXED0}`, sliced via `c0_subexpr!` (`lccdStepSub`, `lccdCoordSub`,
   `lccdSweepSub`) into `< 300`-LOC decls proving geometric primal suboptimality contraction
   `q^K H0 + l0LeafECyc Rg / (1 - q)` and refreshed residual `theta_cand` accuracy.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdWp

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
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Memory Layout & Pure Helpers (`<= std3`) -/

private def RefrExpMem (probPtr betaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs : List (BitVec 64))
    (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ Rrest

private theorem refr_mem_equiv (probPtr betaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs : List (BitVec 64)) (R : Mem 64 → Prop) :
    ∃ Rrest : Mem 64 → Prop, ∀ (rWs : List (BitVec 64)) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ R) m0 ↔
      RefrExpMem probPtr betaPtr rPtr ps pb betaWs rWs Rrest m0 := by
  refine ⟨array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          (if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆ R, fun rWs m0 => ?_⟩
  unfold ProbMem BwenProbMem BwenProbStruct.toWords RefrExpMem
  constructor <;> exact fun h => sep_cast h (by ac_rfl)

private def LccdExpMem (probPtr assignPtr betaPtr thetaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (assignBs : List (BitVec 8))
    (betaWs thetaWs rWs : List (BitVec 64)) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array (t := i8) assignPtr assignBs ⋆
    array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rWs ⋆ Rrest

private theorem lccd_mem_equiv (probPtr assignPtr betaPtr thetaPtr rPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (assignBs : List (BitVec 8)) (R : Mem 64 → Prop) :
    ∃ Rrest : Mem 64 → Prop, ∀ (betaWs thetaWs rWs : List (BitVec 64)) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rWs ⋆ R) m0 ↔
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaWs thetaWs rWs
        Rrest m0 := by
  refine ⟨(if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆ R, fun b t r m0 => ?_⟩
  unfold ProbMem BwenProbMem BwenProbStruct.toWords LccdExpMem
  constructor <;> exact fun h => sep_cast h (by ac_rfl)

private theorem lccd_rangeSum_zero {k : Nat} (f : Fin k → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]

private theorem lccd_decodeLo_some {loW : BitVec 64} {v : Rat}
    (h : decodeLoBound loW = some (some v)) : f64IsFinite loW = true ∧ f64ValRat loW = v := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite loW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h

private theorem lccd_decodeHi_some {hiW : BitVec 64} {v : Rat}
    (h : decodeHiBound hiW = some (some v)) : f64IsFinite hiW = true ∧ f64ValRat hiW = v := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite hiW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h

private theorem lccd_val_zero_of_not_ne {w : BitVec 64}
    (hf : f64IsFinite w = true) (hne : fcmpLeaf .ne .d w 0#64 = false) :
    f64ValRat w = 0 := by
  have h1 := fcmpLeaf_eq_rat_ne hf f64IsFinite_zero
  rw [f64ValRat_zero] at h1
  exact Classical.byContradiction fun h0 => Bool.noConfusion ((h1.mpr h0).symm.trans hne)

private theorem lccd_val_ne_zero_of_ne {w : BitVec 64}
    (hf : f64IsFinite w = true) (hne : fcmpLeaf .ne .d w 0#64 = true) :
    f64ValRat w ≠ 0 := by
  have h1 := (fcmpLeaf_eq_rat_ne hf f64IsFinite_zero).mp hne
  rwa [f64ValRat_zero] at h1

private theorem floatResultRel_exists_d (u : Float.Model.UnpackedFloat) :
    ∃ r : BitVec 64, floatResultRel .d u r := by
  unfold floatResultRel; split
  · exact ⟨0x7FF8000000000000#64, by decide⟩
  · exact ⟨packFloat .d u, rfl⟩

private theorem lccd_partial_abs_le_Mr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (i : Fin n) (k : Nat) :
    (B.y i).abs + rangeSum 0 k (fun q => (B.X i q * β q).abs) ≤ R.M_r := by
  have hle : rangeSum 0 k (fun q => (B.X i q * β q).abs) ≤
      finSum (fun q => (B.X i q * β q).abs) := by
    unfold rangeSum; refine finSum_le fun q => ?_
    split; exact Rat.le_refl; exact rat_abs_nonneg _
  have htot := (regime_res_abs_le_Mr R hβ i).1
  grind

/-! ## 2. Function 10: `bwen_l0_vsolv_refresh_res_wp` (`<= std3`) -/

set_option maxHeartbeats 500000 in
public theorem bwen_l0_vsolv_refresh_res_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0VsolvRefreshResSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_refresh_res_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, rWs, R, hm, hVal, hpMax, hbetaLen, hrLen, hQ⟩
  unfold Func.wp bwen_l0_vsolv_refresh_res_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hxLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hyLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let β : RVec P.p := fun q => f64ValRat (betaWs.getD q.val 0#64)
  obtain ⟨Rrest, hMemEq⟩ := refr_mem_equiv probPtr betaPtr rPtr ps pb betaWs R
  have hmExp : RefrExpMem probPtr betaPtr rPtr ps pb betaWs rWs Rrest mem := (hMemEq rWs mem).mp hm
  clear hm
  unfold RefrExpMem at hmExp
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) mL => ∃ rCur : List (BitVec 64),
          i.toNat ≤ P.n ∧ rCur.length = P.n ∧
          RefrExpMem probPtr betaPtr rPtr ps pb betaWs rCur Rrest mL ∧
          ∀ (loVal hiVal : RVec P.p)
            (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
            (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
            (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)),
            (∀ q : Fin P.p, f64IsFinite (betaWs.getD q.val 0#64) = true) →
            (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β →
            ∀ k : Fin P.n, k.val < i.toNat →
              f64IsFinite (rCur.getD k.val 0#64) = true ∧
              (f64ValRat (rCur.getD k.val 0#64) -
                (P.toBwenProblem loVal hiVal hlo hhi hcurv).res β k).abs ≤ l0LeafDeltaR0 Rg)
        (fun (i, ()) _ => P.n - i.toNat)
        (fun Jo hJo => ?_) (fun Jo (i, ()) mL hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨rWs, Nat.zero_le _, hrLen, hmExp, fun _ _ _ _ _ _ _ _ _ hk => by simp at hk⟩
      · rcases hinv with ⟨rCur, hiLe, hrCurL, hmL, hRowsOk⟩
        unfold RefrExpMem at hmL
        sym =>
          fsteps_nogrp
          · -- `i < n`: inner loop `j = 0..p` computing `s = y[i] - sum_j X[j*n+i] * beta[j]`
            ftactic =>
              have hiLt : i.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
              let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
              have hyE : pb.yWs[i.toNat]'(by omega) = pb.yWs.getD i.toNat 0#64 :=
                getElem_eq_getD pb.yWs 0#64 (by omega) rfl
              have hyF : f64IsFinite (pb.yWs[i.toNat]'(by omega)) = true := by
                rw [hyE]; exact (hyVal iFin).1
              have hyV : f64ValRat (pb.yWs[i.toNat]'(by omega)) = P.y iFin := by
                rw [hyE]; exact (hyVal iFin).2
              refine wp_loop_inv_same (ts := [f64, i64])
                (fun (s, j, ()) => j.toNat ≤ P.p ∧
                  ∀ (loVal hiVal : RVec P.p)
                    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
                    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)),
                    (∀ q : Fin P.p, f64IsFinite (betaWs.getD q.val 0#64) = true) →
                    (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β →
                    f64IsFinite s = true ∧
                    (f64ValRat s - (P.y iFin - rangeSum 0 j.toNat (fun q => P.X iFin q * β q))).abs
                      ≤ (ratPow (1 + u64) (j.toNat + 1) - 1) *
                        ((P.y iFin).abs + rangeSum 0 j.toNat (fun q => (P.X iFin q * β q).abs)) +
                        (j.toNat : Rat) * ratPow (1 + u64) j.toNat * eta64)
                (fun (_, j, ()) => P.p - j.toNat)
                (fun Ji hJi => ?_) (fun Ji (s, j, ()) hinvI ihI => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    refine ⟨Nat.zero_le _, fun loVal hiVal hlo hhi hcurv Rg _ _ => ⟨hyF, ?_⟩⟩
                    have h0n : ((0 : BitVec 64)).toNat = 0 := rfl
                    rw [h0n, lccd_rangeSum_zero, lccd_rangeSum_zero, hyV,
                      show P.y iFin - (P.y iFin - 0) = 0 by grind,
                      show (0 : Rat).abs = 0 by decide, ratPow_succ, ratPow_zero]
                    have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg (P.y iFin))
                    simp; grind
              · rcases hinvI with ⟨hjLe, hsOk⟩
                sym =>
                  fsteps_nogrp
                  · -- `j < p`: `if (bj != 0.0) { s = s - X[j*n+i] * bj }` -> join `Jbj`
                    ftactic =>
                      have hjLt : j.toNat < P.p := by omega
                      have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hpMax; omega)
                      let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
                      have hltIdx : i.toNat + j.toNat * ps.n.toNat < pb.xWs.length := by
                        rw [hPn, hxLen]
                        have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
                        rw [Nat.succ_mul] at h1; rw [Nat.mul_comm P.n P.p]; omega
                      have hbE : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                        getElem_eq_getD betaWs 0#64 (by omega) rfl
                      have hxE : pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx =
                          pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 :=
                        getElem_eq_getD pb.xWs 0#64 hltIdx (by rw [hPn]; omega)
                      refine wp_join_same (ts := [f64])
                        (fun (sN, ()) => ∀ (loVal hiVal : RVec P.p)
                          (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
                          (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                          (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)),
                          (∀ q : Fin P.p, f64IsFinite (betaWs.getD q.val 0#64) = true) →
                          (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β →
                          f64IsFinite sN = true ∧
                          (f64ValRat sN -
                            (P.y iFin - rangeSum 0 (j.toNat + 1) (fun q => P.X iFin q * β q))).abs ≤
                            (ratPow (1 + u64) (j.toNat + 2) - 1) *
                              ((P.y iFin).abs +
                                rangeSum 0 (j.toNat + 1) (fun q => (P.X iFin q * β q).abs)) +
                              ((j.toNat + 1 : Nat) : Rat) * ratPow (1 + u64) (j.toNat + 1) * eta64)
                        (fun Jbj (sN, ()) hsN => ?_) (fun Jbj hJbj => ?_)
                      · sym =>
                          fsteps_nogrp
                          · tactic => rw [hj1]; omega
                          · tactic => rw [hj1]; exact ⟨by omega, hsN⟩
                      · sym =>
                          fsteps_nogrp
                          · -- `bj != 0.0`
                            tactic =>
                              intro loVal hiVal hlo hhi hcurv Rg hβFin hβBox
                              have ⟨hsF, hsErr⟩ := hsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox
                              have hMr413 := (l0_regime_pow2_bounds Rg hpMax).1
                              have hStep := rn_refresh_step
                                (xW := pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx)
                                (bW := betaWs[j.toNat]'(by omega))
                                hjLt hpMax Rg.M_r_nonneg
                                (Rat.le_trans hMr413 (pow2Z_le_of_le (by omega)))
                                (lccd_partial_abs_le_Mr Rg hβBox iFin (j.toNat + 1)) hsF hsErr
                                (by rw [hxE]; exact (hxVal iFin jFin).1)
                                (by rw [hxE]; exact (hxVal iFin jFin).2)
                                (by rw [hbE]; exact hβFin jFin) (by rw [hbE])
                                (by assumption) (by assumption)
                              exact ⟨hStep.2.1, hStep.2.2⟩
                          · -- `!(bj != 0.0)` -> skip
                            tactic =>
                              intro loVal hiVal hlo hhi hcurv Rg hβFin hβBox
                              have ⟨hsF, hsErr⟩ := hsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox
                              have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := by
                                rw [hbE]; exact hβFin jFin
                              have hb0 : β jFin = 0 := by
                                dsimp only [β]; rw [← hbE]
                                exact lccd_val_zero_of_not_ne hbF (by assumption)
                              exact ⟨hsF, rn_refresh_skip hjLt hb0 hsErr⟩
                  · -- Exit inner loop `j = p`: measure decrease
                    tactic => rw [hi1]; omega
                  · -- Exit inner loop `j = p`: store `r_out[i] = s`, preserve invariant
                    tactic =>
                      have hjEq : j.toNat = P.p := by omega
                      refine ⟨rCur.set i.toNat s, by rw [hi1]; omega,
                        by simp [hrCurL], by unfold RefrExpMem; framecalc,
                        fun loVal hiVal hlo hhi hcurv Rg hβFin hβBox k hk => ?_⟩
                      rw [hi1] at hk
                      by_cases hki : k.val = i.toNat
                      · have hkeq : k = iFin := Fin.ext hki
                        subst hkeq
                        rw [getD_set_self _ _ _ _ (by omega)]
                        have ⟨hsF, hsErr⟩ := hsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox
                        rw [hjEq] at hsErr
                        exact ⟨hsF, rn_refresh_finish Rg hpMax hβBox iFin hsErr⟩
                      · rw [getD_set_ne _ _ _ _ _ (by omega)]
                        exact hRowsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox k (by omega)
          · -- Exit outer loop `i = n`
            tactic =>
              have hiEq : i.toNat = P.n := by omega
              exact hQ rCur mL hrCurL ((hMemEq rCur mL).mpr hmL)
                (fun loVal hiVal hlo hhi hcurv Rg hβFin hβBox k =>
                  hRowsOk loVal hiVal hlo hhi hcurv Rg hβFin hβBox k (by omega))

#assert_std3 bwen_l0_vsolv_refresh_res_wp

/-! ## 3. Structural Sub-ASTs (`c0_subexpr!`) for `bwen_l0_vsolv_leaf_ccd` -/

private c0_subexpr! lccdSweepSub from bwen_l0_vsolv_leaf_ccd_body at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! lccdCoordSub from bwen_l0_vsolv_leaf_ccd_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzT,
   to_call "bwen_l0_vsolv_refresh_res", callSkip 0]

private c0_subexpr! lccdStepSub from bwen_l0_vsolv_leaf_ccd_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzT,
   to_call "bwen_l0_vsolv_refresh_res", callSkip 1, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzT, to_group 1]

private c0_subexpr! lccdProxSub from bwen_l0_vsolv_leaf_ccd_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzT,
   to_call "bwen_l0_vsolv_refresh_res", callSkip 1, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzT, to_group 1, body 0, to_jnz 1, jnzF, to_group 1]

/-! ## 4. Per-Sweep Coordinate Invariant & Active-Coordinate Step (`lccd_fixed1_step_wp`) -/

private def LccdCoordInv (P : UnifiedProb) (lam0 : RVec P.p) (assignBs : List (BitVec 8))
    (beta0Ws betaCur rCur : List (BitVec 64)) (j : Nat) : Prop :=
  ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun i => ratSq (P.X i q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
    let β0 : RVec P.p := fun q => f64ValRat (beta0Ws.getD q.val 0#64)
    (∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
    B_a.BoxFeas β0 →
    (∀ q : Fin P.p, f64IsFinite (betaCur.getD q.val 0#64) = true) ∧
    (∀ i : Fin P.n, f64IsFinite (rCur.getD i.val 0#64) = true) ∧
    ∃ steps : List (ApproxStep P.p),
      steps.map ApproxStep.coord = (List.finRange P.p).take j ∧
      (∀ st ∈ steps, st.accepted = true) ∧
      (∀ st ∈ steps, B_a.lo st.coord ≤ st.value ∧ st.value ≤ B_a.hi st.coord) ∧
      (∀ pre st suf, steps = pre ++ st :: suf →
        (st.value - B_a.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0LeafEpsCoordCMin Rg ∧
        (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
          (st.value - B_a.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0LeafEpsCoord Rg)) ∧
      (fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64)) = approxCycle steps β0 ∧
      ∀ i : Fin P.n,
        (f64ValRat (rCur.getD i.val 0#64) - B_a.res (approxCycle steps β0) i).abs ≤
          l0LeafDriftBound Rg j

private theorem lccd_coordInv_snoc {P : UnifiedProb} {lam0 : RVec P.p}
    {assignBs : List (BitVec 8)} {beta0Ws betaCur betaCur' rCur rCur' : List (BitVec 64)}
    {j : Nat} (hjLt : j < P.p)
    (hPrev : LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j)
    (hStep : ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
      (hcurv : ∀ q : Fin P.p, 0 < finSum (fun i => ratSq (P.X i q)) + P.rho q)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
      let β0 : RVec P.p := fun q => f64ValRat (beta0Ws.getD q.val 0#64)
      let β : RVec P.p := fun q => f64ValRat (betaCur.getD q.val 0#64)
      (∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
      B_a.BoxFeas β0 →
      (∀ q : Fin P.p, f64IsFinite (betaCur.getD q.val 0#64) = true) →
      B_a.BoxFeas β →
      (∀ i : Fin P.n, f64IsFinite (rCur.getD i.val 0#64) = true) →
      (∀ i : Fin P.n, (f64ValRat (rCur.getD i.val 0#64) - B_a.res β i).abs ≤
        l0LeafDriftBound Rg j) →
      ∃ bnewW : BitVec 64,
        f64IsFinite bnewW = true ∧
        B_a.lo ⟨j, hjLt⟩ ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B_a.hi ⟨j, hjLt⟩ ∧
        ((f64ValRat bnewW - B_a.coordTarget β ⟨j, hjLt⟩).abs ≤ l0LeafEpsCoordCMin Rg ∧
         (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
           (f64ValRat bnewW - B_a.coordTarget β ⟨j, hjLt⟩).abs ≤ l0LeafEpsCoord Rg)) ∧
        (∀ q : Fin P.p, f64IsFinite (betaCur'.getD q.val 0#64) = true) ∧
        (fun q : Fin P.p => f64ValRat (betaCur'.getD q.val 0#64)) =
          setCoord β ⟨j, hjLt⟩ (f64ValRat bnewW) ∧
        (∀ i : Fin P.n, f64IsFinite (rCur'.getD i.val 0#64) = true ∧
          (f64ValRat (rCur'.getD i.val 0#64) -
            B_a.res (setCoord β ⟨j, hjLt⟩ (f64ValRat bnewW)) i).abs ≤
            l0LeafDriftBound Rg (j + 1))) :
    LccdCoordInv P lam0 assignBs beta0Ws betaCur' rCur' (j + 1) := by
  intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf Pl0 B_a β0 hβ0Fin hβ0Box
  obtain ⟨hβF, hrF, steps, hMap, hAcc, hBox, hErr, hCyc, hrDrift⟩ :=
    hPrev hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0Fin hβ0Box
  have hβBox : B_a.BoxFeas (fun q => f64ValRat (betaCur.getD q.val 0#64)) := by
    rw [hCyc]; exact leaf_approxCycle_boxFeas steps hβ0Box (fun s hs _ => hBox s hs)
  obtain ⟨bnewW, _, hloB, hhiB, hEps, hβ'F, hβ'Eq, hr'Ok⟩ :=
    hStep hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0Fin hβ0Box hβF hβBox hrF
      (hCyc ▸ hrDrift)
  refine ⟨hβ'F, fun i => (hr'Ok i).1, steps ++ [⟨⟨j, hjLt⟩, f64ValRat bnewW, true⟩], ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [List.map_append, hMap, leaf_finRange_take_succ hjLt]; rfl
  · intro st hst; rcases List.mem_append.mp hst with h1 | h2
    · exact hAcc st h1
    · simp at h2; subst h2; rfl
  · intro st hst; rcases List.mem_append.mp hst with h1 | h2
    · exact hBox st h1
    · simp at h2; subst h2; exact ⟨hloB, hhiB⟩
  · intro pre st suf hsp
    rcases leaf_list_split_of_snoc hsp with ⟨rfl, rfl, rfl⟩ | ⟨suf', _, hsuf⟩
    · rw [← hCyc]; exact hEps
    · exact hErr pre st suf' hsuf
  · rw [leaf_approxCycle_snoc_accepted, ← hCyc]; exact hβ'Eq
  · intro i; rw [leaf_approxCycle_snoc_accepted, ← hCyc]; exact (hr'Ok i).2

private theorem lccd_dot_pair_step {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0ValidProb P lam0} {hlo : ∀ q, P.lo q = some (loVal q)}
    {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {a : Fin P.p → NodeState}
    {β : RVec P.p} {rCur : List (BitVec 64)} {i : Nat} (hiLt : i < P.n) (jFin : Fin P.p)
    (hpMax : P.p ≤ l0VsolvMaxP)
    (hβBox : (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β)
    (hrF : ∀ k : Fin P.n, f64IsFinite (rCur.getD k.val 0#64) = true)
    (hrDr : ∀ k : Fin P.n, (f64ValRat (rCur.getD k.val 0#64) -
      (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β k).abs ≤
      l0LeafDriftBound Rg jFin.val)
    {x2 xr xW rW rX2p rX2 rXrp rXr : BitVec 64}
    (hx2F : f64IsFinite x2 = true) (hx2NN : 0 ≤ f64ValRat x2) (hxrF : f64IsFinite xr = true)
    (h0Z : i = 0 → f64ValRat x2 = 0 ∧ f64ValRat xr = 0)
    (hx2E : (f64ValRat x2 - rangeSum 0 i (fun k => P.X k jFin * P.X k jFin)).abs ≤
      (ratPow (1 + u64) i - 1) * rangeSum 0 i (fun k => (P.X k jFin * P.X k jFin).abs) +
        (i : Rat) * ratPow (1 + u64) i * eta64)
    (hxrE : (f64ValRat xr -
        rangeSum 0 i (fun k => P.X k jFin * f64ValRat (rCur.getD k.val 0#64))).abs ≤
      (ratPow (1 + u64) i - 1) *
        rangeSum 0 i (fun k => (P.X k jFin * f64ValRat (rCur.getD k.val 0#64)).abs) +
        (i : Rat) * ratPow (1 + u64) i * eta64)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = P.X ⟨i, hiLt⟩ jFin)
    (hrEq : rW = rCur.getD i 0#64)
    (hrX2p : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d xW)) rX2p)
    (hrX2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2) (unpackFloat .d rX2p)) rX2)
    (hrXrp : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d rW)) rXrp)
    (hrXr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d xr) (unpackFloat .d rXrp)) rXr) :
    f64IsFinite rX2 = true ∧ 0 ≤ f64ValRat rX2 ∧ f64IsFinite rXr = true ∧
    (f64ValRat rX2 - rangeSum 0 (i + 1) (fun k => P.X k jFin * P.X k jFin)).abs ≤
      (ratPow (1 + u64) (i + 1) - 1) * rangeSum 0 (i + 1) (fun k => (P.X k jFin * P.X k jFin).abs) +
        ((i + 1 : Nat) : Rat) * ratPow (1 + u64) (i + 1) * eta64 ∧
    (f64ValRat rXr -
        rangeSum 0 (i + 1) (fun k => P.X k jFin * f64ValRat (rCur.getD k.val 0#64))).abs ≤
      (ratPow (1 + u64) (i + 1) - 1) *
        rangeSum 0 (i + 1) (fun k => (P.X k jFin * f64ValRat (rCur.getD k.val 0#64)).abs) +
        ((i + 1 : Nat) : Rat) * ratPow (1 + u64) (i + 1) * eta64 := by
  let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  have hBds := l0_regime_pow2_bounds Rg hpMax
  have hX2Le : rangeSum 0 (i + 1) (fun k => (P.X k jFin * P.X k jFin).abs) ≤
      (P.n : Rat) * ratSq Rg.M_X := by
    have hc : (P.n : Rat) * ratSq Rg.M_X = (P.n : Rat) * (Rg.M_X * Rg.M_X) := rfl
    rw [hc, ← finSum_const (n := P.n)]; unfold rangeSum; refine finSum_le fun k => ?_
    split
    · dsimp only; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX k jFin) (Rg.hX k jFin)
    · exact Rat.mul_nonneg Rg.hMX Rg.hMX
  have hrHat : ∀ k : Fin P.n, (f64ValRat (rCur.getD k.val 0#64)).abs ≤ l0LeafMrHat Rg := fun k => by
    have ht := rat_abs_add_le
      (f64ValRat (rCur.getD k.val 0#64) - B_a.res β k) (B_a.res β k)
    rw [show f64ValRat (rCur.getD k.val 0#64) - B_a.res β k + B_a.res β k =
      f64ValRat (rCur.getD k.val 0#64) by grind] at ht
    have h1 := Rat.le_trans (hrDr k) (l0LeafDriftBound_le_max Rg hpMax (Nat.le_of_lt jFin.isLt))
    have h2 : (B_a.res β k).abs ≤ Rg.M_r := (regime_res_abs_le_Mr R_a hβBox k).2
    unfold l0LeafMrHat; grind
  have hXrLe : rangeSum 0 (i + 1) (fun k => (P.X k jFin * f64ValRat (rCur.getD k.val 0#64)).abs) ≤
      (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg := by
    have hc : (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg = (P.n : Rat) * (Rg.M_X * l0LeafMrHat Rg) := by
      grind
    rw [hc, ← finSum_const (n := P.n)]; unfold rangeSum; refine finSum_le fun k => ?_
    split
    · dsimp only; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX k jFin) (hrHat k)
    · exact Rat.mul_nonneg Rg.hMX (l0LeafMrHat_nonneg Rg)
  have hXr634 : (P.n : Rat) * Rg.M_X * l0LeafMrHat Rg ≤ pow2Z 634 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMX
      (maxDim_le_pow2Z20 Rg.hDims.2.1) Rg.hNoOverflow.1 (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX)
      (l0LeafMrHat_nonneg Rg) h1 hBds.2.2.2.1 (c := 634) (by omega)
  have hS1 := rn_dot_step (x := fun k => P.X k jFin) (y := fun k => P.X k jFin)
    hiLt P.hn.2 (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _))
    (Rat.le_trans hBds.2.2.2.2.1 (pow2Z_le_of_le (by omega))) hX2Le hx2F
    (fun h => (h0Z h).1) hx2E hxF hxV hxF hxV hrX2p hrX2
  have hS2 := rn_dot_step (x := fun k => P.X k jFin)
    (y := fun k => f64ValRat (rCur.getD k.val 0#64)) hiLt P.hn.2
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) (l0LeafMrHat_nonneg Rg))
    (Rat.le_trans hXr634 (pow2Z_le_of_le (by omega))) hXrLe hxrF
    (fun h => (h0Z h).2) hxrE hxF hxV (by rw [hrEq]; exact hrF ⟨i, hiLt⟩) (by rw [hrEq]) hrXrp hrXr
  exact ⟨hS1.2.1, hS1.2.2.2 hx2NN (ratSq_nonneg _), hS2.2.1, hS1.2.2.1, hS2.2.2.1⟩

private def LccdXuncRel (lpW lnW curvW gW xuncW : BitVec 64) : Prop :=
  (f64ValRat lpW < f64ValRat gW → f64IsFinite gW = true →
    ∃ numW, floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
      floatResultRel .d (UnpackedFloat.div .binary64
        (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) ∧
  (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW → f64IsFinite gW = true →
    ∃ numW, floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
      floatResultRel .d (UnpackedFloat.div .binary64
        (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) ∧
  (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
    f64IsFinite gW = true → xuncW = 0#64)

private def LccdDotEnd (P : UnifiedProb) (lam0 : RVec P.p) (assignBs : List (BitVec 8))
    (beta0Ws rCur : List (BitVec 64)) (j : Nat) (hjLt : j < P.p) (x2 xr : BitVec 64) : Prop :=
  ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
    let β0 : RVec P.p := fun q => f64ValRat (beta0Ws.getD q.val 0#64)
    let rVec : RVec P.n := fun k => f64ValRat (rCur.getD k.val 0#64)
    (∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
    B_a.BoxFeas β0 →
    f64IsFinite x2 = true ∧ 0 ≤ f64ValRat x2 ∧ f64IsFinite xr = true ∧
    (f64ValRat x2 - rangeSum 0 P.n (fun k => P.X k ⟨j, hjLt⟩ * P.X k ⟨j, hjLt⟩)).abs ≤
      (ratPow (1 + u64) P.n - 1) *
        rangeSum 0 P.n (fun k => (P.X k ⟨j, hjLt⟩ * P.X k ⟨j, hjLt⟩).abs) +
        (P.n : Rat) * ratPow (1 + u64) P.n * eta64 ∧
    (f64ValRat xr - rangeSum 0 P.n (fun k => P.X k ⟨j, hjLt⟩ * rVec k)).abs ≤
      (ratPow (1 + u64) P.n - 1) *
        rangeSum 0 P.n (fun k => (P.X k ⟨j, hjLt⟩ * rVec k).abs) +
        (P.n : Rat) * ratPow (1 + u64) P.n * eta64

private theorem lccd_prox_curv_g {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {assignBs : List (BitVec 8)} {beta0Ws betaCur rCur : List (BitVec 64)}
    {j : BitVec 64} {x2 xr : BitVec 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hjLt : j.toNat < P.p) (hbLen : betaCur.length = P.p)
    (hne1 : assignBs.getD j.toNat 0#8 ≠ 1#8)
    (hInv : LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j.toNat)
    (hDotEnd : LccdDotEnd P lam0 assignBs beta0Ws rCur j.toNat hjLt x2 xr)
    (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hLeaf : ∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec)
    (hβ0F : ∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true)
    (hβ0B : (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p assignBs)).BoxFeas (fun q => f64ValRat (beta0Ws.getD q.val 0#64)))
    (curvW x2bW gW : BitVec 64)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2) (unpackFloat .d (pb.rhoWs.getD j.toNat 0#64))) curvW)
    (hx2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2) (unpackFloat .d (betaCur[j.toNat]'(by omega)))) x2bW)
    (hgRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d xr) (unpackFloat .d x2bW)) gW) :
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
    let β : RVec P.p := fun q => f64ValRat (betaCur.getD q.val 0#64)
    let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
    (f64IsFinite curvW = true ∧ Rg.cMin / 4 ≤ f64ValRat curvW ∧
      0 < f64ValRat curvW ∧ (f64ValRat curvW - B_a.curv jFin).abs ≤ Rg.δ_a) ∧
    (f64IsFinite x2bW = true ∧ f64IsFinite gW = true ∧
      (f64ValRat gW - (B_a.colSq jFin * β jFin + B_a.corr β jFin)).abs ≤ l0LeafDeltaC Rg) ∧
    (∀ (xuncW bnewW diffW : BitVec 64),
      LccdXuncRel (pb.lpWs.getD j.toNat 0#64) (pb.lnWs.getD j.toNat 0#64) curvW gW xuncW →
      (let b1 := if fcmpLeaf .lt .d xuncW (pb.loWs.getD j.toNat 0#64)
         then pb.loWs.getD j.toNat 0#64 else xuncW
       bnewW = if fcmpLeaf .gt .d b1 (pb.hiWs.getD j.toNat 0#64)
         then pb.hiWs.getD j.toNat 0#64 else b1) →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bnewW)
        (unpackFloat .d (betaCur[j.toNat]'(by omega)))) diffW →
      f64IsFinite xuncW = true ∧ f64IsFinite bnewW = true ∧
      B_a.lo jFin ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B_a.hi jFin ∧
      (f64ValRat bnewW - B_a.coordTarget β jFin).abs ≤ l0LeafEpsCoordCMin Rg ∧
      (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
        (f64ValRat bnewW - B_a.coordTarget β jFin).abs ≤ l0LeafEpsCoord Rg) ∧
      f64IsFinite diffW = true ∧
      (f64ValRat diffW = 0 ↔ f64ValRat bnewW = β jFin)) := by
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hCoordVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
  have hne0 : decodeAssign P.p assignBs jFin ≠ .fixed0 := by
    unfold decodeAssign decodeNodeState; dsimp only [jFin]; rw [ite_eq_right hne1]
    split <;> intro h <;> cases h
  have hboldE : betaCur[j.toNat]'(by omega) = betaCur.getD j.toNat 0#64 :=
    getElem_eq_getD betaCur 0#64 (by omega) rfl
  let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
  let β : RVec P.p := fun q => f64ValRat (betaCur.getD q.val 0#64)
  have ⟨hx2F, hx2NN, hxrF, hx2E, hxrE⟩ :=
    hDotEnd hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
  have ⟨hβF, _, steps, _, _, hBox, _, hCyc, hrDr⟩ :=
    hInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
  have hβBoxA : B_a.BoxFeas β := by
    dsimp only [β]; rw [hCyc]; exact leaf_approxCycle_boxFeas steps hβ0B (fun s hs _ => hBox s hs)
  have hloD : decodeLoBound (pb.loWs.getD j.toNat 0#64) = some (some (loVal jFin)) := by
    rw [(hCoordVal jFin).2.2.2.2.2.2.1, hlo jFin]
  have hhiD : decodeHiBound (pb.hiWs.getD j.toNat 0#64) = some (some (hiVal jFin)) := by
    rw [(hCoordVal jFin).2.2.2.2.2.2.2, hhi jFin]
  have hloEq := lccd_decodeLo_some hloD
  have hhiEq := lccd_decodeHi_some hhiD
  have hBaLo : B_a.lo jFin = loVal jFin := by
    dsimp only [B_a, leafBwenProb, Pl0, toL0BwenProb, UnifiedProb.toBwenProblem]; simp [hne0]
  have hBaHi : B_a.hi jFin = hiVal jFin := by
    dsimp only [B_a, leafBwenProb, Pl0, toL0BwenProb, UnifiedProb.toBwenProblem]; simp [hne0]
  have hBase := leaf_ccd_coord_curv_g_prox (leafRegimeOf Pl0 Rg (decodeAssign P.p assignBs))
    hpMax jFin hβBoxA (by intro i; dsimp only [β]; rw [hCyc]; exact hrDr i)
    hx2F hx2NN (rn_dot_finish P.hn.2 hx2E) hxrF (rn_dot_finish P.hn.2 hxrE)
    (hCoordVal jFin).2.2.2.2.1 (hCoordVal jFin).2.2.2.2.2.1
    (by rw [hboldE]; exact hβF jFin) (by rw [hboldE])
    (hCoordVal jFin).1 (hCoordVal jFin).2.1 (hCoordVal jFin).2.2.1 (hCoordVal jFin).2.2.2.1
    hloEq.1 (by rw [hloEq.2, hBaLo]) hhiEq.1 (by rw [hhiEq.2, hBaHi])
    hcurvRel hx2bRel hgRel
  exact ⟨hBase.1, hBase.2.1, fun xuncW bnewW diffW hxR hbn hdiff =>
    hBase.2.2 xuncW bnewW diffW (fun h => hxR.1 h hBase.2.1.2.1)
      (fun h1 h2 => hxR.2.1 h1 h2 hBase.2.1.2.1) (fun h1 h2 => hxR.2.2 h1 h2 hBase.2.1.2.1)
      hbn hdiff⟩

set_option maxHeartbeats 800000 in
private theorem lccd_prox_update_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr assignPtr betaPtr thetaPtr rPtr nBV j xjPtr x2 xr iDead curvW : BitVec 64}
    {Jout : Cont []}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {assignBs : List (BitVec 8)} {beta0Ws betaCur thetaWs rCur : List (BitVec 64)}
    {Rrest : Mem 64 → Prop} {mem : Mem 64}
    (hnBV : nBV = ps.n) (hxjPtr : xjPtr = ps.pX + j * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hjLt : j.toNat < P.p) (hbLen : betaCur.length = P.p) (hrLen : rCur.length = P.n)
    (hne1 : assignBs.getD j.toNat 0#8 ≠ 1#8)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2) (unpackFloat .d (pb.rhoWs.getD j.toNat 0#64))) curvW)
    (hInv : LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j.toNat)
    (hDotEnd : LccdDotEnd P lam0 assignBs beta0Ws rCur j.toNat hjLt x2 xr)
    (hmExp : LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaCur thetaWs
      rCur Rrest mem)
    (hJout : ∀ (betaN rN : List (BitVec 64)) (mN : Mem 64),
      betaN.length = P.p → rN.length = P.n →
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN thetaWs rN
        Rrest mN →
      LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) → Jout () mN) :
    wp Γ Q X (lccdProxSub probPtr betaPtr rPtr nBV j (Jout, ()) xjPtr x2 xr iDead curvW) mem := by
  subst hnBV; subst hxjPtr
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hxLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hlpLen : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnLen : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoLen : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloLen : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiLen : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoordVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
  have hlpE : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
  have hlnE : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
  have hloE : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.loWs 0#64 (by omega) rfl
  have hhiE : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
  have hboldE : betaCur[j.toNat]'(by omega) = betaCur.getD j.toNat 0#64 :=
    getElem_eq_getD betaCur 0#64 (by omega) rfl
  have hmSaved := hmExp
  unfold LccdExpMem at hmExp
  unfold lccdProxSub
  sym =>
    fstep
    ftactic =>
      have hJc : ∀ (iAny : BitVec 64) (betaN rN : List (BitVec 64)) (mN : Mem 64),
          betaN.length = P.p → rN.length = P.n →
          LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN thetaWs rN
            Rrest mN →
          LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) →
          J (iAny, ()) mN := fun iAny betaN rN mN hbN hrN hmN hInvN => by
        apply hJ (iAny, ()) mN
        sym => fsteps; tactic => exact hJout betaN rN mN hbN hrN hmN hInvN
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `iv_is_finite(curv) && curv > 0.0`: `g` computed -> `xunc` join!
          ftactic =>
            rename_i x2bW hx2bRel hgRel
            let gW := r
            refine wp_join_same (ts := [f64])
              (fun (xuncW, ()) =>
                LccdXuncRel (pb.lpWs[j.toNat]'(by omega)) (pb.lnWs[j.toNat]'(by omega))
                  curvW gW xuncW) ?_ ?_
            · -- After `xunc` join: clamp `b1` (`wp_join_same`), clamp `bnew` (`wp_join_same`)
              rintro Jx ⟨xuncW, ⟨⟩⟩ hxuncRel
              refine wp_join_same (ts := [f64])
                (fun (b1W, ()) =>
                  b1W = if fcmpLeaf .lt .d xuncW (pb.loWs[j.toNat]'(by omega))
                        then pb.loWs[j.toNat]'(by omega) else xuncW) ?_ ?_
              · rintro Jb1 ⟨b1W, ⟨⟩⟩ hb1Eq
                refine wp_join_same (ts := [f64])
                  (fun (bnewW, ()) =>
                    bnewW = if fcmpLeaf .gt .d b1W (pb.hiWs[j.toNat]'(by omega))
                            then pb.hiWs[j.toNat]'(by omega) else b1W) ?_ ?_
                · rintro Jbn ⟨bnewW, ⟨⟩⟩ hbnEq
                  sym =>
                    fstep
                    ftactic =>
                      have hJbn2 : ∀ (iAny : BitVec 64) (betaN rN : List (BitVec 64)) (mN : Mem 64),
                          betaN.length = P.p → rN.length = P.n →
                          LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN
                            thetaWs rN Rrest mN →
                          LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) →
                          J (iAny, ()) mN := fun iAny betaN rN mN hbN hrN hmN hInvN => by
                        apply hJ (iAny, ()) mN
                        sym => fsteps; tactic => exact hJc iAny betaN rN mN hbN hrN hmN hInvN
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · -- `iv_is_finite(bnewW)` -> enter `if (finite(diff) && diff != 0.0)`
                          fstep
                          ftactic =>
                            rename_i hdiffRel
                            let diffW := r
                            have hJdf : ∀ (iAny : BitVec 64) (betaN rN : List (BitVec 64))
                                (mN : Mem 64), betaN.length = P.p → rN.length = P.n →
                                LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs
                                  betaN thetaWs rN Rrest mN →
                                LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) →
                                J (iAny, ()) mN := fun iAny betaN rN mN hbN hrN hmN hInvN => by
                              apply hJ (iAny, ()) mN
                              sym => fsteps
                                     tactic => exact hJbn2 iAny betaN rN mN hbN hrN hmN hInvN
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · -- `finite(diff) && diff != 0.0`: update `beta` + `r` loop!
                                ftactic =>
                                  refine wp_loop_inv (ts := [i64])
                                    (fun (ir, ()) mR => ∃ rNew : List (BitVec 64),
                                      ir.toNat ≤ P.n ∧ rNew.length = P.n ∧
                                      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb
                                        assignBs (betaCur.set j.toNat bnewW) thetaWs rNew Rrest mR ∧
                                      ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
                                        (hlo : ∀ q, P.lo q = some (loVal q))
                                        (hhi : ∀ q, P.hi q = some (hiVal q))
                                        (hcurv : ∀ q : Fin P.p,
                                          0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
                                        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi
                                          hcurv))
                                        (M_lam0 : Rat),
                                        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg
                                          M_lam0 →
                                        (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
                                        let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
                                        let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
                                        let β0 : RVec P.p :=
                                          fun q => f64ValRat (beta0Ws.getD q.val 0#64)
                                        let β : RVec P.p :=
                                          fun q => f64ValRat (betaCur.getD q.val 0#64)
                                        let β' := setCoord β jFin (f64ValRat bnewW)
                                        (∀ q : Fin P.p,
                                          f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
                                        B_a.BoxFeas β0 →
                                        (∀ k : Fin P.n, k.val < ir.toNat →
                                          f64IsFinite (rNew.getD k.val 0#64) = true ∧
                                          (f64ValRat (rNew.getD k.val 0#64) - B_a.res β' k).abs ≤
                                            l0LeafDriftBound Rg (j.toNat + 1)) ∧
                                        (∀ k : Fin P.n, ir.toNat ≤ k.val →
                                          rNew.getD k.val 0#64 = rCur.getD k.val 0#64))
                                    (fun (ir, ()) _ => P.n - ir.toNat)
                                    (fun Jr hJr => ?_) (fun Jr (ir, ()) mR hinvR ihR => ?_)
                                  · sym =>
                                      fsteps
                                      tactic =>
                                        exact ⟨rCur, Nat.zero_le _, hrLen,
                                          by unfold LccdExpMem; framecalc,
                                          fun _ _ _ _ _ _ _ _ _ _ _ _ =>
                                            ⟨fun _ h => by simp at h, fun _ _ => rfl⟩⟩
                                  · rcases hinvR with ⟨rNew, hirLe, hrNewL, hmR, hrUpd⟩
                                    unfold LccdExpMem at hmR
                                    sym =>
                                      fsteps_nogrp
                                      · -- `ir < n`: `r_cand[ir] = r_cand[ir] - diff * xj[ir]`
                                        ftactic =>
                                          have hirLt : ir.toNat < P.n := by omega
                                          have hir1 := bv64_add1_toNat ir
                                            (by unfold bwenMaxDim at hPnMax; omega)
                                          have hltIdx :
                                              ir.toNat + j.toNat * ps.n.toNat < pb.xWs.length := by
                                            rw [hPn, hxLen]
                                            have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n :=
                                              Nat.mul_le_mul_right P.n hjLt
                                            rw [Nat.succ_mul] at h1
                                            rw [Nat.mul_comm P.n P.p]; omega
                                          sym =>
                                            fsteps_nogrp
                                            · tactic => rw [hir1]; omega
                                            · tactic =>
                                                let rNewW := r
                                                refine ⟨rNew.set ir.toNat rNewW,
                                                  by rw [hir1]; omega,
                                                  by simp [hrNewL],
                                                  by unfold LccdExpMem; framecalc,
                                                  fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                                                    hLeaf hβ0F hβ0B => ?_⟩
                                                have ⟨hDone, hRest⟩ :=
                                                  hrUpd hl0 loVal hiVal hlo hhi hcurv Rg M_lam0
                                                    hReg hLeaf hβ0F hβ0B
                                                have ⟨hβF, hrF, steps, _, _, hBox, _, hCyc, hrDr⟩ :=
                                                  hInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg
                                                    hLeaf hβ0F hβ0B
                                                have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen
                                                  hne1 hInv hDotEnd hl0 loVal hiVal hlo hhi hcurv
                                                  Rg M_lam0 hReg hLeaf hβ0F hβ0B curvW x2bW gW
                                                  hcurvRel hx2bRel hgRel
                                                have hProx := hCG.2.2 xuncW bnewW diffW
                                                  (by rwa [← hlpE, ← hlnE])
                                                  (by dsimp only; rw [← hloE, ← hhiE, ← hb1Eq]
                                                      exact hbnEq) hdiffRel
                                                let Pl0 :=
                                                  toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
                                                let B_a :=
                                                  leafBwenProb Pl0 (decodeAssign P.p assignBs)
                                                let R_a :=
                                                  leafRegimeOf Pl0 Rg (decodeAssign P.p assignBs)
                                                have hβBoxA : B_a.BoxFeas
                                                    (fun q =>
                                                      f64ValRat (betaCur.getD q.val 0#64)) := by
                                                  rw [hCyc]
                                                  exact leaf_approxCycle_boxFeas steps hβ0B
                                                    (fun s hs _ => hBox s hs)
                                                let irFin : Fin P.n := ⟨ir.toNat, hirLt⟩
                                                have hxE :
                                                    pb.xWs[ir.toNat + j.toNat * ps.n.toNat]'hltIdx =
                                                    pb.xWs.getD (j.toNat * P.n + ir.toNat) 0#64 :=
                                                  getElem_eq_getD pb.xWs 0#64 hltIdx
                                                    (by rw [hPn]; omega)
                                                have hrEq : rNew[ir.toNat]'(by omega) =
                                                    rCur.getD ir.toNat 0#64 := by
                                                  rw [getElem_eq_getD rNew 0#64 (by omega) rfl]
                                                  exact hRest irFin (Nat.le_refl _)
                                                let xCurW :=
                                                  pb.xWs[ir.toNat + j.toNat * ps.n.toNat]'hltIdx
                                                have hRu := leaf_ccd_res_update_step
                                                  (xW := xCurW) (rW := rNew[ir.toNat]'(by omega))
                                                  R_a hpMax jFin irFin hβBoxA
                                                  (by rw [hboldE]; exact hβF jFin)
                                                  (by rw [hboldE]) hProx.2.1
                                                  ⟨hProx.2.2.1, hProx.2.2.2.1⟩ hdiffRel
                                                  hProx.2.2.2.2.2.2.1
                                                  (by dsimp only [xCurW]; rw [hxE]
                                                      exact (hxVal irFin jFin).1)
                                                  (by dsimp only [xCurW]; rw [hxE]
                                                      exact (hxVal irFin jFin).2)
                                                  (by rw [hrEq]; exact hrF irFin)
                                                  (by rw [hrEq, hCyc]; exact hrDr irFin)
                                                  (by assumption) (by assumption)
                                                constructor
                                                · intro k hk; rw [hir1] at hk
                                                  by_cases hki : k.val = ir.toNat
                                                  · have : k = irFin := Fin.ext hki; subst this
                                                    rw [getD_set_self _ _ _ _ (by omega)]
                                                    exact ⟨hRu.2.1, hRu.2.2⟩
                                                  · rw [getD_set_ne _ _ _ _ _ (by omega)]
                                                    exact hDone k (by omega)
                                                · intro k hk; rw [hir1] at hk
                                                  rw [getD_set_ne _ _ _ _ _ (by omega)]
                                                  exact hRest k (by omega)
                                      · -- Exit residual update loop (`ir = n`) -> jump `hJdf`!
                                        tactic =>
                                          have hirEq : ir.toNat = P.n := by omega
                                          apply hJdf ir (betaCur.set j.toNat bnewW) rNew mR
                                            (by simp [hbLen]) hrNewL hmR
                                          refine lccd_coordInv_snoc hjLt hInv
                                            fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
                                              hβ0F hβ0B hβF _ _ _ => ?_
                                          have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen hne1
                                            hInv hDotEnd hl0 loVal hiVal hlo hhi hcurv Rg M_lam0
                                            hReg hLeaf hβ0F hβ0B curvW x2bW gW hcurvRel hx2bRel
                                            hgRel
                                          have hProx := hCG.2.2 xuncW bnewW diffW
                                            (by rwa [← hlpE, ← hlnE])
                                            (by dsimp only; rw [← hloE, ← hhiE, ← hb1Eq]
                                                exact hbnEq) hdiffRel
                                          have hDone := (hrUpd hl0 loVal hiVal hlo hhi hcurv Rg
                                            M_lam0 hReg hLeaf hβ0F hβ0B).1
                                          refine ⟨bnewW, hProx.2.1, hProx.2.2.1, hProx.2.2.2.1,
                                            ⟨hProx.2.2.2.2.1, hProx.2.2.2.2.2.1⟩, fun q => ?_,
                                            leaf_setCoord_of_getD_update betaCur jFin bnewW hbLen,
                                            fun k => hDone k (by omega)⟩
                                          by_cases hqj : q.val = j.toNat
                                          · rw [hqj, getD_set_self _ _ _ _ (by omega)]
                                            exact hProx.2.1
                                          · rw [getD_set_ne _ _ _ _ _ (by omega)]; exact hβF q
                              -- `!finite(diff)` or `diff == 0.0`
                              all_goals
                                tactic =>
                                  apply hJdf iDead betaCur rCur mem hbLen hrLen hmSaved
                                  refine lccd_coordInv_snoc hjLt hInv
                                    fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F
                                      hβ0B hβF _ hrF hrDr => ?_
                                  have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen hne1 hInv
                                    hDotEnd hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F
                                    hβ0B curvW x2bW gW hcurvRel hx2bRel hgRel
                                  have hProx := hCG.2.2 xuncW bnewW diffW
                                    (by rwa [← hlpE, ← hlnE])
                                    (by dsimp only; rw [← hloE, ← hhiE, ← hb1Eq]; exact hbnEq)
                                    hdiffRel
                                  first
                                  | exact False.elim (((f64IsFinite_iff_expMask _).mp
                                      hProx.2.2.2.2.2.2.1) (by assumption))
                                  | (have hd0 : f64ValRat diffW = 0 :=
                                       lccd_val_zero_of_not_ne hProx.2.2.2.2.2.2.1 (by assumption)
                                     have hEqB : f64ValRat bnewW =
                                         f64ValRat (betaCur.getD j.toNat 0#64) :=
                                       hProx.2.2.2.2.2.2.2.mp hd0
                                     have hSetEq : setCoord
                                         (fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64))
                                         jFin (f64ValRat bnewW) =
                                         (fun q : Fin P.p =>
                                           f64ValRat (betaCur.getD q.val 0#64)) := by
                                       funext q; unfold setCoord
                                       by_cases hq : q = jFin
                                       · subst hq; simp; exact hEqB
                                       · simp [hq]
                                     refine ⟨bnewW, hProx.2.1, hProx.2.2.1, hProx.2.2.2.1,
                                       ⟨hProx.2.2.2.2.1, hProx.2.2.2.2.2.1⟩, hβF, hSetEq.symm,
                                       fun k => ⟨hrF k, ?_⟩⟩
                                     rw [hSetEq]
                                     exact Rat.le_trans (hrDr k)
                                       (l0LeafDriftBound_mono Rg (Nat.le_succ _)))
                        · -- `!iv_is_finite(bnewW)` -> impossible under `L0CompleteRegime`!
                          tactic =>
                            apply hJbn2 iDead betaCur rCur mem hbLen hrLen hmSaved
                            refine lccd_coordInv_snoc hjLt hInv
                              fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B _ _
                                _ _ => ?_
                            have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen hne1 hInv hDotEnd
                              hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B curvW
                              x2bW gW hcurvRel hx2bRel hgRel
                            obtain ⟨diffD, hdiffD⟩ := floatResultRel_exists_d
                              (UnpackedFloat.sub .binary64 (unpackFloat .d bnewW)
                                (unpackFloat .d (betaCur[j.toNat]'(by omega))))
                            have hProx := hCG.2.2 xuncW bnewW diffD
                              (by rwa [← hlpE, ← hlnE])
                              (by dsimp only; rw [← hloE, ← hhiE, ← hb1Eq]; exact hbnEq) hdiffD
                            exact False.elim
                              (((f64IsFinite_iff_expMask _).mp hProx.2.1) (by assumption))
                · -- Entry INTO `Jbn`: `if (b1 > hi) hi else b1`
                  intro Jbn hJbn
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [ite_eq_left (by assumption)]
                    · tactic =>
                        have hF : fcmpLeaf .gt .d b1W (pb.hiWs[j.toNat]'(by omega)) = false :=
                          by assumption
                        rw [ite_eq_right (by rw [hF]; decide)]
              · -- Entry INTO `Jb1`: `if (xunc < lo) lo else xunc`
                intro Jb1 hJb1
                sym =>
                  fsteps_nogrp
                  · tactic => rw [ite_eq_left (by assumption)]
                  · tactic =>
                      have hF : fcmpLeaf .lt .d xuncW (pb.loWs[j.toNat]'(by omega)) = false :=
                        by assumption
                      rw [ite_eq_right (by rw [hF]; decide)]
            · -- Entry INTO `Jx` (`xunc` join): `if (g > lp) ... else if (g < -ln) ... else 0.0`
              intro Jx hJx
              sym =>
                fsteps_nogrp
                · -- `g > lp`: `xunc = (g - lp) / curv`
                  tactic =>
                    have hlpF : f64IsFinite (pb.lpWs[j.toNat]'(by omega)) = true := by
                      rw [hlpE]; exact (hCoordVal jFin).1
                    refine ⟨fun _ _ => ⟨_, by assumption, by assumption⟩,
                      fun h1 _ hgF => absurd ((fcmpLeaf_eq_rat_gt hgF hlpF).mp (by assumption)) h1,
                      fun h1 _ hgF => absurd ((fcmpLeaf_eq_rat_gt hgF hlpF).mp (by assumption)) h1⟩
                · -- `!(g > lp)` -> inner `else if (g < -ln)` group
                  fstep; fsteps_nogrp
                  · -- `!(g > lp) && g < -ln`: `xunc = (g + ln) / curv`
                    tactic =>
                      have hlpF : f64IsFinite (pb.lpWs[j.toNat]'(by omega)) = true := by
                        rw [hlpE]; exact (hCoordVal jFin).1
                      have hlnF : f64IsFinite (pb.lnWs[j.toNat]'(by omega)) = true := by
                        rw [hlnE]; exact (hCoordVal jFin).2.2.1
                      have hnlF : f64IsFinite
                          ((pb.lnWs[j.toNat]'(by omega)) ^^^ 0x8000000000000000#64) = true := by
                        rw [f64IsFinite_fneg]; exact hlnF
                      refine ⟨fun hlt hgF => False.elim (Bool.noConfusion
                          (((fcmpLeaf_eq_rat_gt hgF hlpF).mpr hlt).symm.trans
                            (by assumption) : true = false)),
                        fun _ _ _ => ⟨_, by assumption, by assumption⟩,
                        fun _ h2 hgF => absurd (by
                          have h := (fcmpLeaf_eq_rat_lt hgF hnlF).mp (by assumption)
                          rwa [f64ValRat_neg] at h) h2⟩
                  · -- `!(g > lp) && !(g < -ln)`: `xunc = 0.0`
                    tactic =>
                      have hlpF : f64IsFinite (pb.lpWs[j.toNat]'(by omega)) = true := by
                        rw [hlpE]; exact (hCoordVal jFin).1
                      have hlnF : f64IsFinite (pb.lnWs[j.toNat]'(by omega)) = true := by
                        rw [hlnE]; exact (hCoordVal jFin).2.2.1
                      have hnlF : f64IsFinite
                          ((pb.lnWs[j.toNat]'(by omega)) ^^^ 0x8000000000000000#64) = true := by
                        rw [f64IsFinite_fneg]; exact hlnF
                      refine ⟨fun hlt hgF => False.elim (Bool.noConfusion
                          (((fcmpLeaf_eq_rat_gt hgF hlpF).mpr hlt).symm.trans
                            (by assumption) : true = false)),
                        fun _ hlt hgF => False.elim (Bool.noConfusion
                          (((fcmpLeaf_eq_rat_lt hgF hnlF).mpr
                            (by rw [f64ValRat_neg]; exact hlt)).symm.trans
                            (by assumption) : true = false)),
                        fun _ _ _ => rfl⟩
        -- Guard failures for `curv`: `!(finite(curv) && curv > 0.0)` -> impossible!
        all_goals
          tactic =>
            apply hJc iDead betaCur rCur mem hbLen hrLen hmSaved
            refine lccd_coordInv_snoc hjLt hInv
              fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B _ _ _ _ => ?_
            obtain ⟨x2bD, hx2bD⟩ := floatResultRel_exists_d
              (UnpackedFloat.mul .binary64 (unpackFloat .d x2)
                (unpackFloat .d (betaCur[j.toNat]'(by omega))))
            obtain ⟨gD, hgD⟩ := floatResultRel_exists_d
              (UnpackedFloat.add .binary64 (unpackFloat .d xr) (unpackFloat .d x2bD))
            have hCG := lccd_prox_curv_g hVal hL0Val hjLt hbLen hne1 hInv hDotEnd hl0 loVal hiVal
              hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B curvW x2bD gD hcurvRel hx2bD hgD
            first
            | exact False.elim (((f64IsFinite_iff_expMask _).mp hCG.1.1) (by assumption))
            | exact False.elim (Bool.noConfusion
                (((fcmpLeaf_gt_zero_iff hCG.1.1).mpr hCG.1.2.2.1).symm.trans
                  (by assumption) : true = false))

set_option maxHeartbeats 400000 in
private theorem lccd_fixed1_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr assignPtr betaPtr thetaPtr rPtr nBV j xjPtr : BitVec 64} {J : Cont []}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {assignBs : List (BitVec 8)} {beta0Ws betaCur thetaWs rCur : List (BitVec 64)}
    {Rrest : Mem 64 → Prop} {mem : Mem 64}
    (hnBV : nBV = ps.n) (hxjPtr : xjPtr = ps.pX + j * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hjLt : j.toNat < P.p) (hbLen : betaCur.length = P.p) (hrLen : rCur.length = P.n)
    (hne1 : assignBs.getD j.toNat 0#8 ≠ 1#8)
    (hInv : LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j.toNat)
    (hmExp : LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaCur thetaWs
      rCur Rrest mem)
    (hJ : ∀ (betaN rN : List (BitVec 64)) (mN : Mem 64),
      betaN.length = P.p → rN.length = P.n →
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN thetaWs rN
        Rrest mN →
      LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) → J () mN) :
    wp Γ Q X (lccdStepSub probPtr betaPtr rPtr nBV j (J, ()) xjPtr) mem := by
  subst hnBV; subst hxjPtr
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hxLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoLen : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let jFin : Fin P.p := ⟨j.toNat, hjLt⟩
  have hmSaved := hmExp
  unfold LccdExpMem at hmExp
  unfold lccdStepSub
  refine wp_loop_inv_same (ts := [f64, f64, i64])
    (fun (x2, xr, i, ()) => i.toNat ≤ P.n ∧
      (i.toNat = 0 → f64ValRat x2 = 0 ∧ f64ValRat xr = 0) ∧
      ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
        (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
        (hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
        let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
        let β0 : RVec P.p := fun q => f64ValRat (beta0Ws.getD q.val 0#64)
        let rVec : RVec P.n := fun k => f64ValRat (rCur.getD k.val 0#64)
        (∀ q : Fin P.p, f64IsFinite (beta0Ws.getD q.val 0#64) = true) →
        B_a.BoxFeas β0 →
        f64IsFinite x2 = true ∧ 0 ≤ f64ValRat x2 ∧ f64IsFinite xr = true ∧
        (f64ValRat x2 - rangeSum 0 i.toNat (fun k => P.X k jFin * P.X k jFin)).abs ≤
          (ratPow (1 + u64) i.toNat - 1) *
            rangeSum 0 i.toNat (fun k => (P.X k jFin * P.X k jFin).abs) +
            (i.toNat : Rat) * ratPow (1 + u64) i.toNat * eta64 ∧
        (f64ValRat xr - rangeSum 0 i.toNat (fun k => P.X k jFin * rVec k)).abs ≤
          (ratPow (1 + u64) i.toNat - 1) *
            rangeSum 0 i.toNat (fun k => (P.X k jFin * rVec k).abs) +
            (i.toNat : Rat) * ratPow (1 + u64) i.toNat * eta64)
    (fun (_, _, i, ()) => P.n - i.toNat)
    (fun Jd hJd => ?_) (fun Jd (x2, xr, i, ()) hinvD ihD => ?_)
  · sym =>
      fsteps
      tactic =>
        have h0n : ((0 : BitVec 64)).toNat = 0 := rfl
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        refine ⟨Nat.zero_le _, fun _ => ⟨hz0, hz0⟩,
          fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨f64IsFinite_zero, by rw [hz0]; exact Rat.le_refl,
            f64IsFinite_zero, ?_, ?_⟩⟩ <;>
        · have h0a : (0 : Rat).abs = 0 := by decide
          rw [h0n, lccd_rangeSum_zero, lccd_rangeSum_zero, hz0, ratPow_zero,
            Rat.sub_self, h0a, Rat.sub_self]
          change (0 : Rat) ≤ 0 * 0 + 0 * 1 * eta64
          rw [Rat.zero_mul, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
          exact Rat.le_refl
  · rcases hinvD with ⟨hiLe, h0Z, hDotOk⟩
    sym =>
      fsteps_nogrp
      · -- `i < n`: step `x2 = x2 + xv * xv; xr = xr + xv * r_cand[i]`
        ftactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
          have hltIdx : i.toNat + j.toNat * ps.n.toNat < pb.xWs.length := by
            rw [hPn, hxLen]
            have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
            rw [Nat.succ_mul] at h1; rw [Nat.mul_comm P.n P.p]; omega
          let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
          have hxE : pb.xWs[i.toNat + j.toNat * ps.n.toNat]'hltIdx =
              pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 :=
            getElem_eq_getD pb.xWs 0#64 hltIdx (by rw [hPn]; omega)
          have hrE : rCur[i.toNat]'(by omega) = rCur.getD i.toNat 0#64 :=
            getElem_eq_getD rCur 0#64 (by omega) rfl
          sym =>
            fsteps_nogrp
            · tactic => rw [hi1]; omega
            · tactic =>
                rename_i rX2p hrX2p rX2 hrX2 rXrp hrXrp hrXr
                rw [hi1]
                refine ⟨by omega, fun h => by omega,
                  fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B => ?_⟩
                have ⟨hx2F, hx2NN, hxrF, hx2E, hxrE⟩ :=
                  hDotOk hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
                have ⟨_, hrF, steps, _, _, hBox, _, hCyc, hrDr⟩ :=
                  hInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
                have hβBoxA := leaf_approxCycle_boxFeas steps hβ0B (fun s hs _ => hBox s hs)
                exact lccd_dot_pair_step hiLt jFin hpMax hβBoxA hrF hrDr hx2F hx2NN hxrF h0Z
                  hx2E hxrE (by rw [hxE]; exact (hxVal iFin jFin).1)
                  (by rw [hxE]; exact (hxVal iFin jFin).2) hrE hrX2p hrX2 hrXrp hrXr
      · -- Exit inner dot loop `i = n` -> dispatch to `lccd_prox_update_wp`!
        ftactic =>
          have hiEq : i.toNat = P.n := by omega
          exact lccd_prox_update_wp rfl rfl hVal hL0Val hjLt hbLen hrLen hne1
            (by rw [← getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl]; assumption) hInv
            (fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B => by
              have h := hDotOk hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
              rwa [hiEq] at h)
            hmSaved hJ

/-! ## 5. Sweep Body (`lccd_sweep_body_wp`) & Entry (`bwen_l0_vsolv_leaf_ccd_wp`) -/

private def LccdSweepInv (P : UnifiedProb) (lam0 : RVec P.p) (assignBs : List (BitVec 8))
    (betaCur : List (BitVec 64)) (sw : Nat) : Prop :=
  ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ q, P.lo q = some (loVal q)) (hhi : ∀ q, P.hi q = some (hiVal q))
    (hcurv : ∀ q : Fin P.p, 0 < finSum (fun i => ratSq (P.X i q)) + P.rho q)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ q : Fin P.p, decodeAssign P.p assignBs q ≠ .undec) →
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
    let β : RVec P.p := fun q => f64ValRat (betaCur.getD q.val 0#64)
    (∀ q : Fin P.p, f64IsFinite (betaCur.getD q.val 0#64) = true) ∧
    B_a.BoxFeas β ∧
    (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
      ∀ γ : RVec P.p, B_a.BoxFeas γ →
        B_a.obj β - B_a.obj γ ≤
          ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) sw * l0LeafH0 Rg +
            l0LeafECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∧
    (∀ (βstar : RVec P.p) (H0 eps : Rat),
      B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
      0 < Rg.D_box2 → 0 < Rg.L → 0 < H0 → 0 < eps →
      l0LeafH0 Rg ≤ H0 →
      4 * l0LeafEwCMin Rg ≤ eps →
      4 * l0LeafEFloorRho0 Rg ≤ Rg.a_ccd * ratSq eps →
      let b_eff := if 1 / H0 ≤ (5 / 32) * Rg.a_ccd then 1 / H0 else (5 / 32) * Rg.a_ccd
      let h := B_a.obj β - B_a.obj βstar
      h ≤ eps ∨ (eps < h ∧ h ≤ H0 ∧ 1 / H0 + b_eff * (sw : Rat) ≤ 1 / h)) ∧
    (∀ (K : Nat) (μK L_max : Rat) (βstar : RVec P.p),
      1 ≤ K → nodeFixed1Count (decodeAssign P.p assignBs) ≤ K →
      RestrictedStrongConvex Pl0 K μK →
      0 ≤ L_max →
      (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed1 → Pl0.colSq j ≤ L_max) →
      B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
      B_a.obj β - B_a.obj βstar ≤
        ratPow (rscCycleFactorQ K μK L_max) sw * l0LeafH0 Rg +
          l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max))

set_option maxHeartbeats 500000 in
private theorem lccd_sweep_body_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hRefr : Γ.Has "bwen_l0_vsolv_refresh_res" bwenL0VsolvRefreshResSpec)
    {probPtr assignPtr betaPtr thetaPtr rPtr nBV pBV sw : BitVec 64} {Jsw : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {assignBs : List (BitVec 8)} {beta0Ws thetaWs r0Ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hassLen : P.p ≤ assignBs.length)
    (hbLen : beta0Ws.length = P.p) (hrLen : r0Ws.length = P.n)
    (hSwInv : LccdSweepInv P lam0 assignBs beta0Ws sw.toNat)
    (hmFull : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
      array64 betaPtr beta0Ws ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr r0Ws ⋆ R) mem)
    (hJsw : ∀ (jOut : BitVec 64) (betaN rN : List (BitVec 64)) (mN : Mem 64),
      betaN.length = P.p → rN.length = P.n →
      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr betaN ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rN ⋆ R) mN →
      LccdSweepInv P lam0 assignBs betaN (sw.toNat + 1) → Jsw (jOut, sw + 1#64, ()) mN) :
    wp Γ Q X (lccdCoordSub probPtr assignPtr betaPtr rPtr nBV pBV (Jsw, ()) sw) mem := by
  subst hnBV; subst hpBV
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  obtain ⟨Rrest, hMemEq⟩ := lccd_mem_equiv probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs R
  unfold lccdCoordSub
  -- Step 1: Call `bwen_l0_vsolv_refresh_res(prob, beta_cand, r_cand)`
  refine head_wp_call (vs := (probPtr, betaPtr, rPtr, ())) rfl
    (hRefr (probPtr, betaPtr, rPtr, ()) mem _ X
      ⟨ps, pb, P, beta0Ws, r0Ws,
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆ R,
        sep_cast hmFull (by ac_rfl), hVal, hpMax, hbLen, hrLen,
        fun r1Ws m1 hr1Len hm1 hr1Ok => ?_⟩)
  have hm1Full : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
      array64 betaPtr beta0Ws ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr r1Ws ⋆ R) m1 :=
    sep_cast hm1 (by ac_rfl)
  have hInitCoord : LccdCoordInv P lam0 assignBs beta0Ws beta0Ws r1Ws 0 := by
    intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf Pl0 B_a β0 hβ0F hβ0B
    have hβ0BoxP : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β0 := fun q => by
      have hlo0 : loVal q ≤ 0 := by have h := (hl0.2.2.2 q).1; rw [hlo q] at h; exact h
      have hhi0 : 0 ≤ hiVal q := by have h := (hl0.2.2.2 q).2.1; rw [hhi q] at h; exact h
      have hq := hβ0B q; dsimp only [B_a, leafBwenProb, Pl0, toL0BwenProb,
        UnifiedProb.toBwenProblem] at hq ⊢
      by_cases h0 : decodeAssign P.p assignBs q = .fixed0
      · simp only [h0, ↓reduceIte] at hq; grind
      · simp only [h0, ↓reduceIte] at hq; exact hq
    have hr1 := hr1Ok loVal hiVal hlo hhi hcurv Rg hβ0F hβ0BoxP
    refine ⟨hβ0F, (fun i => (hr1 i).1), [], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun pre _ _ h => by cases pre <;> simp at h), rfl, fun i => ?_⟩
    rw [l0LeafDriftBound_zero]; exact (hr1 i).2
  -- Step 2: Coordinate loop `j = 0..p`
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) mL => ∃ betaCur rCur : List (BitVec 64),
      j.toNat ≤ P.p ∧ betaCur.length = P.p ∧ rCur.length = P.n ∧
      LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaCur thetaWs rCur
        Rrest mL ∧
      LccdCoordInv P lam0 assignBs beta0Ws betaCur rCur j.toNat)
    (fun (j, ()) _ => P.p - j.toNat)
    (fun Jc hJc => ?_) (fun Jc (j, ()) mL hinvC ihC => ?_)
  · sym =>
      fsteps
      tactic => exact ⟨beta0Ws, r1Ws, Nat.zero_le _, hbLen, hr1Len, (hMemEq _ _ _ m1).mp hm1Full,
        hInitCoord⟩
  · rcases hinvC with ⟨betaCur, rCur, hjLe, hbCurL, hrCurL, hmL, hCInv⟩
    have hmLSaved := hmL
    unfold LccdExpMem at hmL
    sym =>
      fsteps_nogrp
      · -- `j < p`: `if (assign[j] != FIXED0)` -> join `Jcoord`
        fstep
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hpMax; omega)
          have hJstep : ∀ (betaN rN : List (BitVec 64)) (mN : Mem 64),
              betaN.length = P.p → rN.length = P.n →
              LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaN thetaWs rN
                Rrest mN →
              LccdCoordInv P lam0 assignBs beta0Ws betaN rN (j.toNat + 1) → J () mN :=
            fun betaN rN mN hbN hrN hmN hInvN => by
              apply hJ () mN
              sym =>
                fsteps_nogrp
                · tactic => rw [hj1]; omega
                · tactic => rw [hj1]; exact ⟨betaN, rN, by omega, hbN, hrN, hmN, hInvN⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `assign[j] != FIXED0`: dispatch to `lccd_fixed1_step_wp`!
              ftactic =>
                have hne32 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) ≠ 1#32 :=
                  by assumption
                have hne1 : assignBs.getD j.toNat 0#8 ≠ 1#8 := by
                  rw [← getElem_eq_getD assignBs 0#8 (by omega) rfl]
                  intro h; apply hne32; rw [h]; decide
                exact lccd_fixed1_step_wp rfl rfl hVal hL0Val hjLt hbCurL hrCurL hne1 hCInv hmLSaved
                  hJstep
            · -- `assign[j] == FIXED0`: skip with 0 error!
              tactic =>
                have h132 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) = 1#32 :=
                  by assumption
                have h18 : assignBs[j.toNat]'(by omega) = 1#8 := by bv_omega
                have ha0 : decodeAssign P.p assignBs ⟨j.toNat, hjLt⟩ = .fixed0 := by
                  unfold decodeAssign decodeNodeState
                  rw [← getElem_eq_getD assignBs 0#8 (by omega) rfl, h18]; rfl
                apply hJstep betaCur rCur mL hbCurL hrCurL hmLSaved
                refine lccd_coordInv_snoc hjLt hCInv
                  fun hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf _ _ hβF hβBox hrF
                    hrDr => ?_
                let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
                let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
                have hβj0 : f64ValRat (betaCur.getD j.toNat 0#64) = 0 := by
                  have hjB := hβBox ⟨j.toNat, hjLt⟩
                  dsimp only [B_a, leafBwenProb] at hjB; simp only [ha0, ↓reduceIte] at hjB; grind
                have ht0 := leaf_ccd_fixed0_target Pl0 (decodeAssign P.p assignBs) ⟨j.toNat, hjLt⟩
                  ha0 (fun q => f64ValRat (betaCur.getD q.val 0#64))
                have hSetEq : setCoord (fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64))
                    ⟨j.toNat, hjLt⟩ 0 =
                    (fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64)) := by
                  funext q; unfold setCoord
                  by_cases hq : q = ⟨j.toNat, hjLt⟩
                  · subst hq; simp; exact hβj0.symm
                  · simp [hq]
                refine ⟨0#64, f64IsFinite_zero,
                  (by dsimp only [B_a, leafBwenProb]; simp [ha0, f64ValRat_zero]),
                  (by dsimp only [B_a, leafBwenProb]; simp [ha0, f64ValRat_zero]),
                  ⟨(by rw [f64ValRat_zero, ht0, show (0 : Rat) - 0 = 0 by grind,
                        show (0 : Rat).abs = 0 by decide]
                       exact l0LeafEpsCoordCMin_nonneg Rg),
                   (fun hρPos _ => by
                      rw [f64ValRat_zero, ht0, show (0 : Rat) - 0 = 0 by grind,
                        show (0 : Rat).abs = 0 by decide]
                      exact l0LeafEpsCoord_nonneg Rg hρPos)⟩,
                  hβF, (by rw [f64ValRat_zero, hSetEq]), fun i => ⟨hrF i, ?_⟩⟩
                rw [f64ValRat_zero, hSetEq]
                exact Rat.le_trans (hrDr i) (l0LeafDriftBound_mono Rg (Nat.le_succ _))
      · -- Exit coordinate loop (`j = p`): apply cycle contraction + rho0 + RSC steps!
        tactic =>
          have hjEq : j.toNat = P.p := by omega
          apply hJsw j betaCur rCur mL hbCurL hrCurL ((hMemEq betaCur thetaWs rCur mL).mpr hmLSaved)
          intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
          have ⟨hβ0F, hβ0B, hPrevRho, hPrevBox, hPrevRsc⟩ :=
            hSwInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
          obtain ⟨hβF, _, steps, hMap, hAcc, hBox, hErr, hCyc, _⟩ :=
            hCInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf hβ0F hβ0B
          rw [hjEq, List.take_of_length_le (by simp)] at hMap
          let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
          let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
          let R_a := leafRegimeOf Pl0 Rg (decodeAssign P.p assignBs)
          have hBoxN : B_a.BoxFeas (fun q => f64ValRat (betaCur.getD q.val 0#64)) := by
            rw [hCyc]; exact leaf_approxCycle_boxFeas steps hβ0B (fun s hs _ => hBox s hs)
          refine ⟨hβF, hBoxN, ?_, ?_, ?_⟩
          · intro hρPos hcMinEq γ hγ
            have ⟨_, hCon⟩ := leaf_ccd_cycle_contraction R_a hρPos hcMinEq hMap hAcc hβ0B hBox
              (fun pre st suf hsp => (hErr pre st suf hsp).2 hρPos hcMinEq)
            rw [← hCyc] at hCon
            exact leaf_ccd_geom_step hρPos (hPrevRho hρPos hcMinEq γ hγ) (hCon γ hγ)
          · intro βstar H0 eps hstar hmin hDbox hL hH0p hepsP hH0Le hEw hEfl
            have haPos : 0 < Rg.a_ccd := Rg.a_ccd_pos hDbox hL
            have hbH0 : (if 1 / H0 ≤ (5 / 32) * Rg.a_ccd then 1 / H0 else (5 / 32) * Rg.a_ccd) ≤
                1 / H0 := by split; exact Rat.le_refl; grind
            have hba : (if 1 / H0 ≤ (5 / 32) * Rg.a_ccd then 1 / H0 else (5 / 32) * Rg.a_ccd) ≤
                (5 / 32) * Rg.a_ccd := by split; assumption; exact Rat.le_refl
            have hStep := (leaf_ccd_cycle_rho0_step Pl0 Rg (decodeAssign P.p assignBs) hMap hAcc
              hβ0B hstar hBox (fun pre st suf hsp => (hErr pre st suf hsp).1) hDbox hL).2
            rw [← hCyc] at hStep
            exact reciprocal_trapping_step haPos hepsP hbH0 hba hEw hEfl hStep
              (hPrevBox βstar H0 eps hstar hmin hDbox hL hH0p hepsP hH0Le hEw hEfl)
          · intro K μK L_max βstar hK1 hcard hrsc hLnn hL hstar hmin
            have hStep := (leaf_ccd_cycle_rsc_step Pl0 Rg (decodeAssign P.p assignBs) hLeaf hK1
              hcard hrsc hLnn hL hMap hAcc hβ0B hstar hBox
              (fun pre st suf hsp => (hErr pre st suf hsp).1)).2
            rw [← hCyc] at hStep
            exact leaf_ccd_rsc_geom_step hrsc.1
              (hPrevRsc K μK L_max βstar hK1 hcard hrsc hLnn hL hstar hmin) hStep

set_option maxHeartbeats 500000 in
public theorem bwen_l0_vsolv_leaf_ccd_wp (Γ : Env)
    (hRefr : Γ.Has "bwen_l0_vsolv_refresh_res" bwenL0VsolvRefreshResSpec) :
    ∀ xs m Q X, bwenL0VsolvLeafCcdSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_leaf_ccd_body xs m Q X := by
  rintro ⟨probPtr, assignPtr, betaPtr, thetaPtr, rPtr, maxIters, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, betaWs, thetaWs, rWs, assignBs, R, hm, hVal, hL0Val,
      hassLen, _hassLt, hbLen, htLen, hrLen, hQ⟩
  unfold Func.wp bwen_l0_vsolv_leaf_ccd_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  obtain ⟨Rrest, hMemEq⟩ := lccd_mem_equiv probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs R
  have hmExp := (hMemEq betaWs thetaWs rWs mem).mp hm
  clear hm
  unfold LccdExpMem at hmExp
  -- Phase 1: zero-init loop `while (j < p) beta_cand[j] = 0.0`
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) m0 => ∃ betaCur : List (BitVec 64),
          j.toNat ≤ P.p ∧ betaCur.length = P.p ∧
          (∀ k : Fin P.p, k.val < j.toNat → betaCur.getD k.val 0#64 = 0#64) ∧
          LccdExpMem probPtr assignPtr betaPtr thetaPtr rPtr ps pb assignBs betaCur thetaWs rWs
            Rrest m0)
        (fun (j, ()) _ => P.p - j.toNat)
        (fun Jz hJz => ?_) (fun Jz (j, ()) m0 hinvZ ihZ => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨betaWs, Nat.zero_le _, hbLen, fun _ h => by simp at h, hmExp⟩
      · rcases hinvZ with ⟨betaCur, hjLe, hbCurL, hZero, hm0⟩
        have hm0Saved := hm0
        unfold LccdExpMem at hm0
        sym =>
          fsteps_nogrp
          · -- `j < p`: measure decrease
            tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hpMax; omega)
              rw [hj1]; omega
          · -- `j < p`: `beta_cand[j] = 0.0`, preserve invariant
            tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hpMax; omega)
              refine ⟨betaCur.set j.toNat 0#64, by rw [hj1]; omega,
                by simp [hbCurL], fun k hk => ?_, by unfold LccdExpMem; framecalc⟩
              rw [hj1] at hk
              by_cases hkj : k.val = j.toNat
              · rw [hkj, getD_set_self _ _ _ _ (by omega)]
              · rw [getD_set_ne _ _ _ _ _ (by omega)]; exact hZero k (by omega)
          · -- Exit zero-init (`j = p`): dispatch to `lccdSweepSub` (`while (sw < max_iters)`)!
            ftactic =>
              have hjEq : j.toNat = P.p := by omega
              have hInitSw : LccdSweepInv P lam0 assignBs betaCur 0 := by
                intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
                let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
                let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
                have hVec0 : (fun q : Fin P.p => f64ValRat (betaCur.getD q.val 0#64)) =
                    fun _ => 0 :=
                  funext fun q => by rw [hZero q (by omega), f64ValRat_zero]
                have hBox0 : B_a.BoxFeas (fun _ => 0) := fun q => by
                  have hlo0 : loVal q ≤ 0 := by
                    have h := (hl0.2.2.2 q).1; rw [hlo q] at h; exact h
                  have hhi0 : 0 ≤ hiVal q := by
                    have h := (hl0.2.2.2 q).2.1; rw [hhi q] at h; exact h
                  dsimp only [B_a, leafBwenProb, Pl0, toL0BwenProb, UnifiedProb.toBwenProblem]
                  split <;> grind
                refine ⟨fun q => by rw [hZero q (by omega)]; exact f64IsFinite_zero,
                  hVec0 ▸ hBox0, ?_, ?_, ?_⟩
                · intro hρPos _ γ hγ
                  rw [hVec0, ratPow_zero]
                  have h0Le := l0Leaf_init_subopt_le Pl0 Rg (decodeAssign P.p assignBs) hγ
                  have hENN := l0LeafECyc_nonneg Rg hρPos
                  have h1qPos : 0 < 1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L := by
                    unfold bwenCycleFactorQ bwenCycleRatioC
                    have hcNN : 0 ≤ 4 * (P.p : Rat) * ratSq Rg.L / ratSq Rg.ρMin :=
                      rat_div_nonneg (Rat.mul_nonneg
                        (by have := Rat.natCast_nonneg (a := P.p); grind) (ratSq_nonneg Rg.L))
                        (rat_mul_pos hρPos hρPos)
                    have h1c : 0 < 1 + 4 * (P.p : Rat) * ratSq Rg.L / ratSq Rg.ρMin := by grind
                    have hne : 1 + 4 * (P.p : Rat) * ratSq Rg.L / ratSq Rg.ρMin ≠ 0 := by grind
                    have heq : 1 - (4 * (P.p : Rat) * ratSq Rg.L / ratSq Rg.ρMin) /
                        (1 + 4 * (P.p : Rat) * ratSq Rg.L / ratSq Rg.ρMin) =
                        1 / (1 + 4 * (P.p : Rat) * ratSq Rg.L / ratSq Rg.ρMin) := by grind
                    rw [heq]; exact rat_div_pos (by decide) h1c
                  have hdivNN := rat_div_nonneg hENN h1qPos
                  rw [Rat.one_mul]
                  exact Rat.le_trans h0Le (by grind : l0LeafH0 Rg ≤ l0LeafH0 Rg + _)
                · intro βstar H0 eps hstar _ _ _ _ hepsP hH0Le _ _
                  rw [hVec0]
                  have hh0 : B_a.obj (fun _ => 0) - B_a.obj βstar ≤ H0 :=
                    Rat.le_trans (l0Leaf_init_subopt_le Pl0 Rg (decodeAssign P.p assignBs) hstar)
                      hH0Le
                  by_cases hle : B_a.obj (fun _ => 0) - B_a.obj βstar ≤ eps
                  · exact Or.inl hle
                  · right
                    have hgt : eps < B_a.obj (fun _ => 0) - B_a.obj βstar := by grind
                    have hinv := rat_one_div_le_one_div (by grind) hh0
                    refine ⟨hgt, hh0, ?_⟩
                    change 1 / H0 + _ * (0 : Rat) ≤ _; grind
                · intro K μK L_max βstar _ _ hrsc _ _ hstar _
                  rw [hVec0, ratPow_zero, Rat.one_mul]
                  have h0Le := l0Leaf_init_subopt_le Pl0 Rg (decodeAssign P.p assignBs) hstar
                  have hq1 := (rscCycleFactorQ_bounds (K := K) (μK := μK) (L_max := L_max) hrsc.1).2
                  have h1qPos : 0 < 1 - rscCycleFactorQ K μK L_max := by grind
                  have hdivNN := rat_div_nonneg
                    (l0LeafECycRsc_nonneg Rg (K := K) (μK := μK) (L_max := L_max) hrsc.1) h1qPos
                  exact Rat.le_trans h0Le (by grind : l0LeafH0 Rg ≤ l0LeafH0 Rg + _)
              -- Outer sweep loop `while (sw < max_iters)`
              refine wp_loop_inv (ts := [i64, i64])
                (fun (_, sw, ()) mS => ∃ betaS rS : List (BitVec 64),
                  sw.toNat ≤ maxIters.toNat ∧ betaS.length = P.p ∧ rS.length = P.n ∧
                  (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                    array64 betaPtr betaS ⋆ array64 thetaPtr thetaWs ⋆
                    array64 rPtr rS ⋆ R) mS ∧
                  LccdSweepInv P lam0 assignBs betaS sw.toNat)
                (fun (_, sw, ()) _ => maxIters.toNat - sw.toNat)
                (fun Jsw hJsw => ?_) (fun Jsw (_, sw, ()) mS hinvS ihS => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨betaCur, rWs, Nat.zero_le _, hbCurL, hrLen,
                    (hMemEq _ _ _ m0).mpr hm0Saved, hInitSw⟩
              · rcases hinvS with ⟨betaS, rS, hswLe, hbSL, hrSL, hmS, hSwInv⟩
                sym =>
                  fsteps_nogrp
                  · -- `sw < max_iters`: dispatch to `lccd_sweep_body_wp`!
                    ftactic =>
                      have hswLt : sw.toNat < maxIters.toNat := by omega
                      have hsw1 : (sw + 1#64).toNat = sw.toNat + 1 :=
                        bv64_add1_toNat sw (by have := maxIters.isLt; omega)
                      exact lccd_sweep_body_wp hRefr rfl rfl hVal hL0Val hassLen hbSL hrSL hSwInv
                        hmS (fun jOut betaN rN mN hbN hrN hmN hInvN =>
                          ihS (jOut, sw + 1#64, ()) mN (by dsimp only; rw [hsw1]; omega)
                            ⟨betaN, rN, by rw [hsw1]; omega, hbN, hrN, hmN, hsw1 ▸ hInvN⟩)
                  · -- Exit sweep loop (`sw = max_iters`): final `refresh_res` into `theta_cand`!
                    ftactic =>
                      have hswEq : sw.toNat = maxIters.toNat := by omega
                      refine head_wp_call (vs := (probPtr, betaPtr, thetaPtr, ())) rfl
                        (hRefr (probPtr, betaPtr, thetaPtr, ()) mS _ X
                          ⟨ps, pb, P, betaS, thetaWs,
                            array (t := i8) assignPtr assignBs ⋆ array64 rPtr rS ⋆ R,
                            sep_cast hmS (by ac_rfl), hVal, hpMax, hbSL, htLen,
                            fun thetaF mF htFL hmF hThetaOk => ?_⟩)
                      sym =>
                        fsteps
                        tactic =>
                          apply hQ betaS thetaF rS mF hbSL htFL hrSL (sep_cast hmF (by ac_rfl))
                          intro hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
                          have ⟨hβF, hβB, hSubRho, hSubBox, hSubRsc⟩ :=
                            hSwInv hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
                          have hβBoxP : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
                              (fun q => f64ValRat (betaS.getD q.val 0#64)) := fun q => by
                            have hlo0 : loVal q ≤ 0 := by
                              have h := (hl0.2.2.2 q).1; rw [hlo q] at h; exact h
                            have hhi0 : 0 ≤ hiVal q := by
                              have h := (hl0.2.2.2 q).2.1; rw [hhi q] at h; exact h
                            have hq := hβB q
                            dsimp only [leafBwenProb, toL0BwenProb,
                              UnifiedProb.toBwenProblem] at hq ⊢
                            by_cases h0 : decodeAssign P.p assignBs q = .fixed0
                            · simp only [h0, ↓reduceIte] at hq; grind
                            · simp only [h0, ↓reduceIte] at hq; exact hq
                          rw [hswEq] at hSubRho hSubBox hSubRsc
                          refine ⟨hβF, hβB, hSubRho, ?_, hSubRsc,
                            hThetaOk loVal hiVal hlo hhi hcurv Rg hβF hβBoxP⟩
                          intro βstar H0 eps hstar hmin hDbox hL hH0p hepsP hH0Le hEw hEfl hK
                          have haPos : 0 < Rg.a_ccd := Rg.a_ccd_pos hDbox hL
                          have hbPos : 0 < (if 1 / H0 ≤ (5 / 32) * Rg.a_ccd then 1 / H0
                              else (5 / 32) * Rg.a_ccd) := by
                            split
                            · exact rat_div_pos (by decide) hH0p
                            · exact rat_mul_pos (by grind) haPos
                          exact reciprocal_trapping_exit_le hepsP hbPos
                            (hSubBox βstar H0 eps hstar hmin hDbox hL hH0p hepsP hH0Le hEw hEfl)
                            (bwenCodeIterBoundRho0_fuel Rg hK)

#assert_std3 bwen_l0_vsolv_leaf_ccd_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdWp
