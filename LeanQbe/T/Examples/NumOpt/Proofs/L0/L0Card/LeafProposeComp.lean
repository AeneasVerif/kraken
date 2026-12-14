/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafNudgeMath
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafProposeTailComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafProposeCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualMathComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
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
# `NumOpt.Proofs.L0Card.LeafProposeComp`: Complete-Leaf WP Proof for `bwen_l0_card_node_propose`

Proves `bwen_l0_card_node_propose_comp_wp` against `bwenL0CardNodeProposeCompSpec` at complete
leaves (`u = 0`, `M = 1`, `zc = false`, BOTH `.atMost K` AND `.exact K`, `<= std3`, zero `sorry`,
zero `maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeTailComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Per-Sweep Sparse Column-Major Leaf Residual Refresh (`propC_leaf_ref_wp`) -/

private theorem partial_abs_le_Mr_ref {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (i : Fin n) (k : Nat) :
    (B.y i).abs + rangeSum 0 k (fun q => (B.X i q * β q).abs) ≤ R.M_r := by
  have hle : rangeSum 0 k (fun q => (B.X i q * β q).abs) ≤
      finSum (fun q => (B.X i q * β q).abs) := by
    unfold rangeSum; refine finSum_le fun q => by split; exact Rat.le_refl; exact rat_abs_nonneg _
  have htot := (regime_res_abs_le_Mr R hβ i).1; grind

private theorem deltaR0K_le_deltaR0 {n p K : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hKp : K ≤ p) : l0LeafDeltaR0K K R.M_y R.M_X R.M_β ≤ l0LeafDeltaR0 R := by
  unfold l0LeafDeltaR0K l0LeafDeltaR0 l0LeafMrK BwenBoxRegime.M_r
  have hKpR : (K : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hKp
  have hMrK_le : R.M_y + (K : Rat) * R.M_X * R.M_β ≤ R.M_y + (p : Rat) * R.M_X * R.M_β := by
    have := Rat.mul_le_mul_of_nonneg_right hKpR (Rat.mul_nonneg R.hMX R.hMβ); grind
  have hMrK_nn : 0 ≤ R.M_y + (K : Rat) * R.M_X * R.M_β := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) R.hMX) R.hMβ
    have := R.hMy; grind
  have h1 := rat_mul_le_mul (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
      (Rat.natCast_nonneg (a := K))) hMrK_nn
    (Rat.mul_le_mul_of_nonneg_left hKpR (by have := u64_pos; grind : 0 ≤ 4 * u64)) hMrK_le
  have h2 := Rat.mul_le_mul_of_nonneg_right hKpR (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
  grind

/-- **Per-Sweep Sparse Column-Major Leaf Residual Refresh WP (`<= std3`):**
Works for ALL `0 ≤ K ≤ P.p`, `supportCount β ≤ K`, and ALL `Rg.ρMin ≥ 0` (including `ρ = 0` Pure
BSS!), producing BOTH `≤ l0LeafDeltaR0K K` (ZERO `p`!) and `≤ l0LeafDeltaR0 Rg`. -/
public theorem propC_leaf_ref_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV pBV : BitVec 64} {Jref : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (K : Nat)
    {lam0Ws bS tW rS : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mSw : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hKp : K ≤ P.p)
    (hbSL : bS.length = P.p) (hrSL : rS.length = P.n)
    (hbSF : ∀ q : Fin P.p, f64IsFinite (bS.getD q.val 0#64) = true)
    (hbSBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas (fun q => f64ValRat (bS.getD q.val 0#64)))
    (hCard : supportCount (fun q : Fin P.p => f64ValRat (bS.getD q.val 0#64)) ≤ K)
    (hmSw : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
    (hAfter : ∀ (jR iR : BitVec 64) (rR : List (BitVec 64)) (mR : Mem 64),
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      let β : RVec P.p := fun q => f64ValRat (bS.getD q.val 0#64)
      rR.length = P.n →
      (∀ k : Fin P.n, f64IsFinite (rR.getD k.val 0#64) = true ∧
        (f64ValRat (rR.getD k.val 0#64) - B_a.res β k).abs ≤
          l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β ∧
        (f64ValRat (rR.getD k.val 0#64) - B_a.res β k).abs ≤ l0LeafDeltaR0 Rg) →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rR R mR →
      Jref (jR, iR, ()) mR) :
    wp Γ Q X (propCLeafRefSub probPtr stPtr nBV pBV (Jref, ())) mSw := by
  subst hnBV hpBV
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 (decodeAssign P.p curBs)
  let R_a := leafRegimeOf Pl0 Rg (decodeAssign P.p curBs)
  let β : RVec P.p := fun q => f64ValRat (bS.getD q.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let nzCnt : Nat → Nat :=
    fun jN => finCount (fun q : Fin P.p => decide (q.val < jN) && decide (β q ≠ 0))
  have hnzLeJ : ∀ jN, jN ≤ P.p → nzCnt jN ≤ jN := fun jN hjN => by
    have h1 : nzCnt jN ≤ finCount (fun q : Fin P.p => decide (q.val < jN)) :=
      finCount_le fun q hq => by simp only [Bool.and_eq_true] at hq; exact hq.1
    have h2 : ∀ m ≤ P.p, finCount (fun q : Fin P.p => decide (q.val < m)) = m := by
      intro m hm; induction m with
      | zero => rw [finCount_congr (g := fun _ => false) (fun _ => by simp)]; exact finCount_false
      | succ m ihm =>
        have hst :=
          LeafDualMathComp.finCount_range_step (p := P.p) (fun _ => true) (j := m) (by omega)
        simp only [Bool.and_true, ↓reduceIte] at hst; rw [hst, ihm (by omega)]
    rw [h2 jN hjN] at h1; exact h1
  have hnzLeK : ∀ jN, nzCnt jN ≤ K := fun jN => by
    have h1 : nzCnt jN ≤ supportCount β := by
      unfold nzCnt supportCount
      refine finCount_le fun q hq => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; simp [hq.2]
    have hCard' : supportCount β ≤ K := hCard
    omega
  unfold propCLeafRefSub
  refine wp_loop_inv (ts := [i64])
    (fun (iC, ()) mC =>
      iC.toNat ≤ P.n ∧ ∃ rC : List (BitVec 64), rC.length = P.n ∧
        (∀ k : Fin P.n, k.val < iC.toNat → rC.getD k.val 0#64 = pb.yWs.getD k.val 0#64) ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rC R mC)
    (fun (iC, ()) _ => P.n - iC.toNat)
    (fun Jc hJc => by
      sym => fsteps; tactic => exact ⟨Nat.zero_le _, rS, hrSL, fun _ h => by simp at h, hmSw⟩)
    (fun Jc (iC, ()) mC ⟨hiLe, rC, hrCL, hInit, hmC⟩ ihC => ?_)
  unfold PropMem at hmC
  sym =>
    fsteps_nogrp
    · tactic =>
        have hiLt : iC.toNat < P.n := by omega
        have hi1 := bv64_add1_toNat iC (by unfold bwenMaxDim at hPnMax; omega)
        rw [hi1]; omega
    · tactic =>
        have hiLt : iC.toNat < P.n := by omega
        have hi1 := bv64_add1_toNat iC (by unfold bwenMaxDim at hPnMax; omega)
        refine ⟨by rw [hi1]; omega, rC.set iC.toNat (pb.yWs[iC.toNat]'(by omega)),
          by simp only [List.length_set]; exact hrCL, fun k hk => ?_, by unfold PropMem; framecalc⟩
        rw [hi1] at hk
        by_cases hki : k.val = iC.toNat
        · rw [hki, getD_set_self rC iC.toNat _ 0#64 (by omega),
            getElem_eq_getD pb.yWs 0#64 (by omega) rfl]
        · rw [getD_set_ne rC iC.toNat k.val _ 0#64 hki]; exact hInit k (by omega)
    · ftactic =>
        have hAllY : ∀ k : Fin P.n, rC.getD k.val 0#64 = pb.yWs.getD k.val 0#64 :=
          fun k => hInit k (by omega)
        refine wp_loop_inv (ts := [i64, i64])
          (fun (jR, _, ()) mR =>
            jR.toNat ≤ P.p ∧ ∃ rR : List (BitVec 64), rR.length = P.n ∧
              (∀ k : Fin P.n, f64IsFinite (rR.getD k.val 0#64) = true ∧
                (nzCnt jR.toNat = 0 → rR.getD k.val 0#64 = pb.yWs.getD k.val 0#64) ∧
                (f64ValRat (rR.getD k.val 0#64) -
                  (P.y k - rangeSum 0 jR.toNat (fun q => P.X k q * β q))).abs ≤
                  (ratPow (1 + u64) (nzCnt jR.toNat + 1) - 1) *
                    ((P.y k).abs + rangeSum 0 jR.toNat (fun q => (P.X k q * β q).abs)) +
                    (nzCnt jR.toNat : Rat) * ratPow (1 + u64) (nzCnt jR.toNat) * eta64) ∧
              PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rR R mR)
          (fun (jR, _, ()) _ => P.p - jR.toNat)
          (fun Jr hJr => by
            sym => fsteps; tactic =>
              have hnz0 : nzCnt 0 = 0 := LeafDualMathComp.finCount_range_zero _
              refine ⟨Nat.zero_le _, rC, hrCL, fun k => ?_, hmC⟩
              rw [hAllY k, show (0 : BitVec 64).toNat = 0 from rfl, hnz0, rangeSum_zero_eq,
                rangeSum_zero_eq, (hyVal k).2, ratPow_succ, ratPow_zero]
              refine ⟨(hyVal k).1, fun _ => rfl, ?_⟩
              have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg (P.y k))
              rw [show P.y k - (P.y k - 0) = 0 by grind, show (0 : Rat).abs = 0 by decide]; grind)
          (fun Jr (jR, iR, ()) mR ⟨hjLe, rR, hrRL, hrROk, hmR⟩ ihR => ?_)
        unfold PropMem at hmR
        sym =>
          fsteps_nogrp
          · fstep
            ftactic =>
              have hjLt : jR.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat jR (by unfold l0CardMaxP at hPpMax; omega)
              let jF : Fin P.p := ⟨jR.toNat, hjLt⟩
              have hbE := getElem_eq_getD bS 0#64 (show jR.toNat < bS.length by omega) rfl
              have hnzStep := LeafDualMathComp.finCount_range_step (p := P.p)
                (fun q : Fin P.p => decide (β q ≠ 0)) hjLt
              have hJcol : ∀ (iN : BitVec 64) (rN : List (BitVec 64)) (mN : Mem 64),
                  (rN.length = P.n ∧
                   (∀ k : Fin P.n, f64IsFinite (rN.getD k.val 0#64) = true ∧
                     (nzCnt (jR.toNat + 1) = 0 → rN.getD k.val 0#64 = pb.yWs.getD k.val 0#64) ∧
                     (f64ValRat (rN.getD k.val 0#64) -
                       (P.y k - rangeSum 0 (jR.toNat + 1) (fun q => P.X k q * β q))).abs ≤
                       (ratPow (1 + u64) (nzCnt (jR.toNat + 1) + 1) - 1) *
                         ((P.y k).abs + rangeSum 0 (jR.toNat + 1) (fun q => (P.X k q * β q).abs)) +
                         (nzCnt (jR.toNat + 1) : Rat) *
                           ratPow (1 + u64) (nzCnt (jR.toNat + 1)) * eta64) ∧
                   PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rN R mN) →
                  J (iN, ()) mN := fun iN rN mN ⟨hrNL, hrNOk, hmN⟩ =>
                hJ (iN, ()) mN (by
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hj1]; omega
                    · tactic => rw [hj1]; exact ⟨by omega, rN, hrNL, hrNOk, hmN⟩)
              clear hJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbjNe0 : β jF ≠ 0 := by
                      dsimp only [β, jF]; rw [← hbE]
                      exact (fcmpLeaf_ne_zero_iff (hbE ▸ hbSF jF)).mp (by assumption)
                    have hnzInc : nzCnt (jR.toNat + 1) = nzCnt jR.toNat + 1 := by
                      dsimp only [nzCnt]; rw [hnzStep]
                      have hne' : β ⟨jR.toNat, hjLt⟩ ≠ 0 := hbjNe0
                      simp only [hne', not_false_eq_true, decide_true, ↓reduceIte]
                    have hxColLen : ((pb.xWs.drop (jR.toNat * ps.n.toNat)).take ps.n.toNat).length =
                        P.n := by rw [hPn]; exact col_take_len hXLen hjLt
                    have hmSplit := (propMem_iff_colMem bS tW rR mR hVal hl0 hjLt).mp hmR
                    clear hmR
                    refine wp_loop_inv (ts := [i64])
                      (fun (iK, ()) mK =>
                        iK.toNat ≤ P.n ∧ ∃ rK : List (BitVec 64), rK.length = P.n ∧
                          (∀ k : Fin P.n, f64IsFinite (rK.getD k.val 0#64) = true ∧
                            (let jj := if k.val < iK.toNat then jR.toNat + 1 else jR.toNat
                             let cc :=
                               if k.val < iK.toNat then nzCnt jR.toNat + 1 else nzCnt jR.toNat
                             (f64ValRat (rK.getD k.val 0#64) -
                               (P.y k - rangeSum 0 jj (fun q => P.X k q * β q))).abs ≤
                               (ratPow (1 + u64) (cc + 1) - 1) *
                                 ((P.y k).abs + rangeSum 0 jj (fun q => (P.X k q * β q).abs)) +
                                 (cc : Rat) * ratPow (1 + u64) cc * eta64)) ∧
                          PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jR bS tW rK R mK)
                      (fun (iK, ()) _ => P.n - iK.toNat)
                      (fun Jk hJk => by
                        sym => fsteps; tactic =>
                          exact ⟨Nat.zero_le _, rR, hrRL, fun k =>
                            ⟨(hrROk k).1, by simpa using (hrROk k).2.2⟩, hmSplit⟩)
                      (fun Jk (iK, ()) mK ⟨hiKLe, rK, hrKL, hrKOk, hmK⟩ ihK => ?_)
                    unfold PropColMem at hmK
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hiKLt : iK.toNat < P.n := by omega
                          have hiK1 := bv64_add1_toNat iK (by unfold bwenMaxDim at hPnMax; omega)
                          rw [hiK1]; omega
                      · tactic =>
                          have hiKLt : iK.toNat < P.n := by omega
                          have hiK1 := bv64_add1_toNat iK (by unfold bwenMaxDim at hPnMax; omega)
                          let iF : Fin P.n := ⟨iK.toNat, hiKLt⟩
                          have hMr415 := (l0_card_base_pow2_bounds Rg hPpMax).1
                          have hRi := hrKOk iF
                          have hnotLt : ¬(iF.val < iK.toNat) := Nat.lt_irrefl iK.toNat
                          simp only [hnotLt, ↓reduceIte] at hRi
                          have hrkE :=
                            getElem_eq_getD rK 0#64 (show iK.toNat < rK.length by omega) rfl
                          have hxE : ((pb.xWs.drop (jR.toNat * ps.n.toNat)).take
                              ps.n.toNat)[iK.toNat]'(by omega) =
                              pb.xWs.getD (jR.toNat * P.n + iK.toNat) 0#64 := by
                            rw [getElem_eq_getD _ 0#64 (by omega) rfl, hPn, col_take_getD hiKLt]
                          rename_i pk pk_h hpk _hm'
                          have hSt := card_refresh_step
                            (xW := ((pb.xWs.drop (jR.toNat * ps.n.toNat)).take
                              ps.n.toNat)[iK.toNat]'(by omega))
                            (bW := bS[jR.toNat]'(by omega))
                            hjLt (hnzLeJ jR.toNat hjLe) hPpMax
                            Rg.M_r_nonneg (Rat.le_trans hMr415 (pow2Z_le_of_le (by omega)))
                            (partial_abs_le_Mr_ref R_a hbSBox iF (jR.toNat + 1))
                            (hrkE ▸ hRi.1) (hrkE ▸ hRi.2)
                            (by rw [hxE]; exact (hxVal iF jF).1)
                            (by rw [hxE]; exact (hxVal iF jF).2)
                            (by rw [hbE]; exact hbSF jF) (by rw [hbE])
                            (by assumption) (by assumption)
                          refine ⟨by rw [hiK1]; omega, pk, by rw [hpk, hrKL],
                            fun k => ?_, by unfold PropColMem; framecalc⟩
                          rw [hiK1, pk_h]
                          by_cases hki : k.val = iK.toNat
                          · have hkEq : k = iF := Fin.ext hki; subst hkEq
                            rw [getD_set_self rK iK.toNat _ 0#64 (by omega)]
                            simp only [iF, Nat.lt_succ_self, ↓reduceIte]; exact ⟨hSt.2.1, hSt.2.2⟩
                          · rw [getD_set_ne rK iK.toNat k.val _ 0#64 hki]
                            have hltIff : (k.val < iK.toNat + 1) ↔ (k.val < iK.toNat) := by omega
                            simp only [hltIff]; exact hrKOk k
                      · tactic =>
                          have hiKEq : iK.toNat = P.n := by omega
                          refine hJcol iK rK mK ⟨hrKL, fun k => ?_,
                            (propMem_iff_colMem bS tW rK mK hVal hl0 hjLt).mpr hmK⟩
                          have hk := hrKOk k; simp only [hiKEq, k.isLt, ↓reduceIte] at hk
                          rw [hnzInc]; exact ⟨hk.1, fun h => by omega, hk.2⟩
                · tactic =>
                    have hbj0 : β jF = 0 := by
                      dsimp only [β, jF]; rw [← hbE]
                      exact val_zero_of_not_ne (hbE ▸ hbSF jF) (by assumption)
                    have hnzEq : nzCnt (jR.toNat + 1) = nzCnt jR.toNat := by
                      dsimp only [nzCnt]; rw [hnzStep]
                      have hz' : β ⟨jR.toNat, hjLt⟩ = 0 := hbj0
                      simp only [hz', not_true_eq_false, decide_false, Bool.false_eq_true,
                        ↓reduceIte, Nat.add_zero]
                    refine hJcol iR rR mR ⟨hrRL, fun k => ⟨(hrROk k).1,
                      fun h0 => (hrROk k).2.1 (by omega), ?_⟩, hmR⟩
                    rw [hnzEq]; exact card_refresh_skip_cnt hjLt hbj0 (hrROk k).2.2
          · tactic =>
              have hjEq : jR.toNat = P.p := by omega
              refine hAfter jR iR rR mR hrRL (fun k => ?_) hmR
              have hk := hrROk k; rw [hjEq] at hk
              have hKbd : (f64ValRat (rR.getD k.val 0#64) - B_a.res β k).abs ≤
                  l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β := by
                by_cases hK0 : K = 0
                · subst hK0
                  have hnz0 : nzCnt P.p = 0 := by have := hnzLeK P.p; omega
                  have hrY := hk.2.1 hnz0
                  have hβAll0 : ∀ q : Fin P.p, β q = 0 := fun q =>
                    Classical.byContradiction fun hne => by
                      have hsc0 : supportCount β = 0 := by
                        have hCard' : supportCount β ≤ 0 := hCard; omega
                      have hall := (finCount_eq_zero_iff _).mp hsc0 q
                      simp [hne] at hall
                  have hresY : B_a.res β k = P.y k := by
                    unfold BwenProblem.res vecSub BwenProblem.matVec
                    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun q => by
                      rw [hβAll0 q]; grind), finSum_zero]
                    change P.y k - 0 = P.y k; grind
                  rw [hrY, (hyVal k).2, hresY, show P.y k - P.y k = 0 by grind,
                    show (0 : Rat).abs = 0 by decide]
                  unfold l0LeafDeltaR0K; grind
                · exact card_refresh_finish_K R_a hPpMax (by omega) (hnzLeK P.p) hKp hbSBox hCard
                    k hk.2.2
              exact ⟨hk.1, hKbd, Rat.le_trans hKbd (deltaR0K_le_deltaR0 Rg hKp)⟩

/-! ## 2. Single-Phase Complete-Leaf Sweep Loop (`propC_phase_wp`) & Main Entry -/

private theorem propC_phase_init_bounds {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {bW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hbZero : ∀ q : Fin P.p, bW.getD q.val 0#64 = 0#64)
    (hrY : ∀ k : Fin P.n, rW.getD k.val 0#64 = pb.yWs.getD k.val 0#64) :
    let a := decodeAssign P.p curBs
    let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
    (∀ q : Fin P.p, f64IsFinite (bW.getD q.val 0#64) = true) ∧
    B_a.BoxFeas (fun q => f64ValRat (bW.getD q.val 0#64)) ∧
    (∀ k : Fin P.n, f64IsFinite (rW.getD k.val 0#64) = true) ∧
    (∀ k : Fin P.n, (f64ValRat (rW.getD k.val 0#64) -
      B_a.res (fun q => f64ValRat (bW.getD q.val 0#64)) k).abs ≤ l0CardDriftBound Rg 0) ∧
    (∀ γ : RVec P.p, B_a.BoxFeas γ →
      B_a.obj (fun q => f64ValRat (bW.getD q.val 0#64)) - B_a.obj γ ≤
        ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) 0 * l0LeafH0 Rg +
          l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) := by
  intro a B_a
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  have hyVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0Eq : (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) = fun _ => 0 := by
    funext q; rw [hbZero q, f64ValRat_zero]
  refine ⟨fun q => by rw [hbZero q]; exact f64IsFinite_zero, ?_,
    fun k => by rw [hrY k]; exact (hyVal k).1, ?_, ?_⟩
  · rw [hb0Eq]; intro q; dsimp only [B_a, leafBwenProb]; split; exact ⟨Rat.le_refl, Rat.le_refl⟩
    exact Pl0.hzero q
  · intro k; rw [hrY k, (hyVal k).2, hb0Eq, l0CardDriftBound_zero]
    have hres0 : B_a.res (fun _ => 0) k = P.y k := by
      unfold BwenProblem.res vecSub BwenProblem.matVec
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by grind), finSum_zero]
      change P.y k - 0 = P.y k; grind
    rw [hres0, show P.y k - P.y k = 0 by grind, show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
  · intro γ hγ; rw [hb0Eq, ratPow_zero]
    have h1 := l0Leaf_init_subopt_le Pl0 Rg a hγ
    have hflNN := l0CardCcdDualFloor_nonneg Rg hReg.1
    have h0le : 0 ≤ l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L) := by
      unfold l0CardCcdDualFloor at hflNN
      have hcMaxPos := l0CardCompleteRegime_cMax_pos hReg
      have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_pos.mpr P.hp.1
      have hcoefPos : 0 < 4 * (P.p : Rat) * Rg.c_max / Rg.ρMin :=
        rat_div_pos (rat_mul_pos (by grind) hcMaxPos) hReg.1
      exact Classical.byContradiction fun hneg => by
        have := rat_mul_pos hcoefPos (by grind :
          0 < -(l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)))
        grind
    have h1m : (1 : Rat) * l0LeafH0 Rg = l0LeafH0 Rg := by grind
    change B_a.obj (fun _ => 0) - B_a.obj γ ≤ l0LeafH0 Rg at h1; grind

private theorem propC_phase_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr uBV nBV pBV kBV x1 x2 maxSw0BV nPhasesBV tolBV : BitVec 64}
    {exactCard : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws bW tW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p) (hu0 : uBV = 0#64) (hM1 : st0.poolM = 1#64)
    (hNp1 : nPhasesBV = 1#64) (hMaxSw0 : maxSw0BV.toNat ≤ l0CardMaxLeafIt)
    (htolF : f64IsFinite tolBV = true) (htolMin : l0CardNudgeMinTol Rg < f64ValRat tolBV)
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hassLen : P.p ≤ curBs.length)
    (hleaf : ∀ j : Fin P.p, decodeAssign P.p curBs j ≠ .undec)
    (hnotZ : ∀ j : Fin P.p, decodeAssign P.p curBs j = .fixed1 → ¬(loVal j = 0 ∧ hiVal j = 0))
    (hbL : bW.length = P.p) (htL : tW.length = P.n) (hrL : rW.length = P.n)
    (hbZero : ∀ q : Fin P.p, bW.getD q.val 0#64 = 0#64)
    (hrY : ∀ k : Fin P.n, rW.getD k.val 0#64 = pb.yWs.getD k.val 0#64)
    (hm0 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m0)
    (hQ : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β' : RVec P.p := fun j => f64ValRat (b'.getD j.val 0#64)
      let θ' : RVec P.n := fun i => f64ValRat (t'.getD i.val 0#64)
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      (∀ j : Fin P.p, f64IsFinite (b'.getD j.val 0#64) = true) →
      (∀ i : Fin P.n, f64IsFinite (t'.getD i.val 0#64) = true) →
      B_a.BoxFeas β' →
      (exactCard = true → ∀ j : Fin P.p, a j = .fixed1 → β' j ≠ 0) →
      (∃ β_ccd : RVec P.p, B_a.BoxFeas β_ccd ∧
        (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤ l0LeafDeltaR0 Rg) ∧
        ((∀ γ : RVec P.p, B_a.BoxFeas γ → B_a.obj β_ccd - B_a.obj γ ≤
            ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) maxSw0BV.toNat * l0LeafH0 Rg +
              l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
          B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd) ≤ l0CardLeafStopGapEff Rg) ∧
        B_a.obj β' - B_a.obj β_ccd ≤
          (if exactCard then (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg else 0)) →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m') :
    wp Γ Q X (propCPhaseSub probPtr lam0Ptr stPtr uBV tolBV nBV pBV kBV exactCard x1 x2 maxSw0BV
      nPhasesBV) m0 := by
  subst hnBV hpBV hu0 hNp1
  let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  obtain ⟨hb0Fin, hb0Box, hr0Fin, hr0Dr, hb0Sub⟩ :=
    propC_phase_init_bounds (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
      (curBs := curBs) hVal hReg hbZero hrY
  unfold propCPhaseSub
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (_, _, phaseBV, ()) mP =>
      (phaseBV = 0#64 ∧ PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R mP) ∨
      (phaseBV = 1#64 ∧ ∃ (bP rP : List (BitVec 64)), bP.length = P.p ∧ rP.length = P.n ∧
        (∀ q : Fin P.p, f64IsFinite (bP.getD q.val 0#64) = true) ∧
        B_a.BoxFeas (fun q => f64ValRat (bP.getD q.val 0#64)) ∧
        ((∀ γ : RVec P.p, B_a.BoxFeas γ →
            B_a.obj (fun q => f64ValRat (bP.getD q.val 0#64)) - B_a.obj γ ≤
              ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) maxSw0BV.toNat * l0LeafH0 Rg +
                l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
          B_a.obj (fun q => f64ValRat (bP.getD q.val 0#64)) -
            B_a.dualObj (B_a.res (fun q => f64ValRat (bP.getD q.val 0#64))) ≤
              l0CardLeafStopGapEff Rg) ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bP tW rP R mP))
    (fun (_, _, phaseBV, ()) _ => 1 - phaseBV.toNat)
    (fun Jph hJph => ?_) (fun Jph (_jPh, _iPh, phaseBV, ()) mP hinvP ihP => ?_)
  · sym => fsteps; tactic => exact Or.inl ⟨rfl, hm0⟩
  · rcases hinvP with ⟨rfl, hmP⟩ | ⟨rfl, bP, rP, hbPL, hrPL, hbPF, hbPBox, hbPGap, hmP⟩
    · -- `phase = 0 < 1`: run `sw < maxSw0BV` sweeps, skip prune (`u = 0`), advance to `phase = 1`
      sym =>
        fsteps_nogrp; fstep
        ftactic =>
          have hAfterMaxSw : ∀ (maxSwBV : BitVec 64), maxSwBV = maxSw0BV → J (maxSwBV, ()) mP := by
            intro maxSwBV hmeq; rw [hmeq]; refine hJ (maxSw0BV, ()) mP ?_; clear hJ
            dsimp only [Blocks.get]
            refine wp_loop_inv (ts := [i64, i64, i64])
              (fun (_, _, swBV, ()) mSw =>
                swBV.toNat ≤ maxSw0BV.toNat ∧
                ∃ (bS rS : List (BitVec 64)),
                  bS.length = P.p ∧ rS.length = P.n ∧
                  (∀ q : Fin P.p, f64IsFinite (bS.getD q.val 0#64) = true) ∧
                  B_a.BoxFeas (fun q => f64ValRat (bS.getD q.val 0#64)) ∧
                  ((∀ γ : RVec P.p, B_a.BoxFeas γ →
                      B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) - B_a.obj γ ≤
                        ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) swBV.toNat * l0LeafH0 Rg +
                          l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
                    (swBV = maxSw0BV ∧
                      B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) -
                        B_a.dualObj (B_a.res (fun q => f64ValRat (bS.getD q.val 0#64))) ≤
                          l0CardLeafStopGapEff Rg)) ∧
                  PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
              (fun (_, _, swBV, ()) _ => maxSw0BV.toNat - swBV.toNat)
              (fun Jsw hJsw => ?_) (fun Jsw (jSw, iSw, swBV, ()) mSw hinvSw ihSw => ?_)
            · sym =>
                fsteps
                tactic =>
                  exact ⟨Nat.zero_le _, bW, rW, hbL, hrL, hb0Fin, hb0Box, Or.inl hb0Sub, hmP⟩
            · rcases hinvSw with ⟨hswLe, bS, rS, hbSL, hrSL, hbSF, hbSBox, hbSGap, hmSw⟩
              sym =>
                fsteps_nogrp
                · fstep
                  ftactic =>
                    have hswLt : swBV.toNat < maxSw0BV.toNat := by omega
                    have hsw1 := bv64_add1_toNat swBV (by unfold l0CardMaxLeafIt at hMaxSw0; omega)
                    have hGapIn : ∀ γ : RVec P.p, B_a.BoxFeas γ →
                        B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) - B_a.obj γ ≤
                          ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) swBV.toNat * l0LeafH0 Rg +
                            l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L) := by
                      rcases hbSGap with h | ⟨heq, _⟩
                      · exact h
                      · subst heq; omega
                    let βSw0 : RVec P.p := fun q => f64ValRat (bS.getD q.val 0#64)
                    have hAfterRef : ∀ (jR iR : BitVec 64) (rRef : List (BitVec 64)) (mRef : Mem
                      64),
                        rRef.length = P.n →
                        (∀ k : Fin P.n, f64IsFinite (rRef.getD k.val 0#64) = true ∧
                          (f64ValRat (rRef.getD k.val 0#64) - B_a.res βSw0 k).abs ≤
                            l0LeafDeltaR0 Rg) →
                        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rRef R mRef →
                        J (jR, iR, ()) mRef := by
                      intro jR iR rRef mRef hrRefL hrRefOk hmRef
                      refine hJ (jR, iR, ()) mRef ?_; clear hJ
                      refine wp_loop_inv (ts := [i64, i64, f64])
                        (fun (jBV, _, maxDBV, ()) mJ =>
                          jBV.toNat ≤ P.p ∧ f64IsFinite maxDBV = true ∧ 0 ≤ f64ValRat maxDBV ∧
                          ∃ (bJ rJ : List (BitVec 64)) (steps : List (ApproxStep P.p)),
                            bJ.length = P.p ∧ rJ.length = P.n ∧
                            steps.map ApproxStep.coord = (List.finRange P.p).take jBV.toNat ∧
                            (∀ st ∈ steps, st.accepted = true) ∧
                            (∀ st ∈ steps, B_a.lo st.coord ≤ st.value ∧ st.value ≤
                              B_a.hi st.coord) ∧
                            (∀ pre st suf, steps = pre ++ st :: suf →
                              (st.value - B_a.coordTarget (approxCycle pre βSw0) st.coord).abs ≤
                                l0CardEpsCoord Rg ∧
                              (1 - u64) * (st.value - approxCycle pre βSw0 st.coord).abs ≤
                                f64ValRat maxDBV) ∧
                            (∀ q : Fin P.p, f64IsFinite (bJ.getD q.val 0#64) = true) ∧
                            (fun q : Fin P.p => f64ValRat (bJ.getD q.val 0#64)) =
                              approxCycle steps βSw0 ∧
                            (∀ k : Fin P.n, f64IsFinite (rJ.getD k.val 0#64) = true ∧
                              (f64ValRat (rJ.getD k.val 0#64) -
                                B_a.res (approxCycle steps βSw0) k).abs ≤
                                l0CardDriftBound Rg (2 * P.p + jBV.toNat)) ∧
                            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ)
                        (fun (jBV, _, _, ()) _ => P.p - jBV.toNat)
                        (fun Jj hJj => ?_) (fun Jj (jBV, iJ, maxDBV, ()) mJ hinvJ ihJ => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                            have hdr0 := l0LeafDeltaR0_le_driftBound Rg
                            refine ⟨Nat.zero_le _, f64IsFinite_zero,
                              by rw [hz0]; exact Rat.le_refl,
                              bS, rRef, [], hbSL, hrRefL, rfl, (fun _ h => by cases h),
                              (fun _ h => by cases h), (fun _ _ _ h => by simp at h), hbSF, rfl,
                              fun k => ⟨(hrRefOk k).1, by
                                rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
                                exact Rat.le_trans (hrRefOk k).2 hdr0⟩, hmRef⟩
                      · rcases hinvJ with ⟨hjLe, hmdF, hmdNN, bJ, rJ, steps, hbJL, hrJL, hCoords,
                          hAcc, hSBox, hSErr, hbJF, hβEq, hrJOk, hmJ⟩
                        have hbJBox : B_a.BoxFeas (fun q => f64ValRat (bJ.getD q.val 0#64)) := by
                          rw [hβEq]
                          exact leaf_approxCycle_boxFeas steps hbSBox (fun s hs _ => hSBox s hs)
                        unfold PropMem at hmJ
                        sym =>
                          fsteps_nogrp
                          · fstep
                            ftactic =>
                              have hjLt : jBV.toNat < P.p := by omega
                              have hj1 :=
                                bv64_add1_toNat jBV (by unfold l0CardMaxP at hPpMax; omega)
                              let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
                              have htJLe : 2 * P.p + jBV.toNat ≤ 3 * P.p := by omega
                              have hAfterActive : ∀ (act : BitVec 32),
                                  (act ≠ 0#32 ↔ curBs[jBV.toNat]'(by omega) ≠ 1#8) →
                                  True ∧ J (act, ()) mJ := by
                                intro act hact; refine ⟨trivial, hJ (act, ()) mJ ?_⟩; clear hJ
                                sym =>
                                  fsteps_nogrp; fstep
                                  ftactic =>
                                    have hJiter : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64))
                                        (vNew : Rat) (mU : Mem 64),
                                        bU.length = P.p → rU.length = P.n →
                                        (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
                                        (fun q : Fin P.p => f64ValRat (bU.getD q.val 0#64)) =
                                          setCoord (approxCycle steps βSw0) jF vNew →
                                        B_a.lo jF ≤ vNew → vNew ≤ B_a.hi jF →
                                        (vNew - B_a.coordTarget (approxCycle steps βSw0) jF).abs ≤
                                          l0CardEpsCoord Rg →
                                        f64IsFinite mdN = true → f64ValRat maxDBV ≤ f64ValRat mdN →
                                        (1 - u64) * (vNew - approxCycle steps βSw0 jF).abs ≤
                                          f64ValRat mdN →
                                        (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
                                          (f64ValRat (rU.getD k.val 0#64) -
                                            B_a.res (setCoord (approxCycle steps βSw0) jF vNew)
                                              k).abs ≤
                                            l0CardDriftBound Rg (2 * P.p + jBV.toNat + 1)) →
                                        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW
                                          rU
                                          R mU →
                                        J (iN, mdN, ()) mU := by
                                      intro iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
                                      intro hmU
                                      refine hJ (iN, mdN, ()) mU ?_; clear hJ
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hj1]; omega
                                        · tactic =>
                                            rw [hj1]
                                            refine ⟨by omega, h8, Rat.le_trans hmdNN h9,
                                              bU, rU, steps ++ [⟨jF, vNew, true⟩], h1, h2, ?_, ?_,
                                                ?_,
                                              ?_, h3, ?_, ?_, hmU⟩
                                            · rw [List.map_append, hCoords,
                                                leaf_finRange_take_succ hjLt]; rfl
                                            · intro st hst
                                              rcases List.mem_append.mp hst with hs1 | hs2
                                              · exact hAcc st hs1
                                              · simp at hs2; subst hs2; rfl
                                            · intro st hst
                                              rcases List.mem_append.mp hst with hs1 | hs2
                                              · exact hSBox st hs1
                                              · simp at hs2; subst hs2; exact ⟨h5, h6⟩
                                            · intro pre st suf hsp
                                              rcases leaf_list_split_of_snoc hsp with
                                                ⟨rfl, rfl, rfl⟩ | ⟨suf', _, hsuf⟩
                                              · exact ⟨h7, h10⟩
                                              · have ⟨he1, he2⟩ := hSErr pre st suf' hsuf
                                                exact ⟨he1, Rat.le_trans he2 h9⟩
                                            · rw [leaf_approxCycle_snoc_accepted]; exact h4
                                            · intro k; rw [leaf_approxCycle_snoc_accepted]
                                              simpa [Nat.add_assoc] using h11 k
                                    clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          have hne1 : curBs[jBV.toNat]'(by omega) ≠ 1#8 :=
                                            hact.mp (by assumption)
                                          have hf1 : a jF = .fixed1 := by
                                            have hnu := hleaf jF
                                            have hne0 : a jF ≠ .fixed0 := by
                                              dsimp only [a, decodeAssign, jF]
                                              rw [← getElem_eq_getD curBs 0#8 (by omega) rfl]
                                              unfold decodeNodeState; simp [hne1]
                                              split <;> decide
                                            cases ha : a jF
                                            · exact absurd ha hnu
                                            · exact absurd ha hne0
                                            · rfl
                                          have hs2 : curBs[jBV.toNat]'(by omega) = 2#8 := by
                                            dsimp only [a, decodeAssign, jF] at hf1
                                            rw [← getElem_eq_getD curBs 0#8 (by omega) rfl] at hf1
                                            unfold decodeNodeState at hf1
                                            simp only [hne1, ↓reduceIte] at hf1
                                            split at hf1; assumption; cases hf1
                                          exact propC_coord_wp (hl0 := hl0) (hlo := hlo)
                                            (hhi := hhi)
                                            (hcurv := hcurv) (Rg := Rg) (M_lam0 := M_lam0) rfl rfl
                                            hVal hReg hjLt htJLe hs2 hf1 hbJL hrJL hbJF hbJBox
                                            (fun k => (hrJOk k).1)
                                            (fun k => by rw [hβEq]; exact (hrJOk k).2)
                                            hmdF hmdNN hmJ
                                            (fun iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
                                              h11 hmU => by
                                                rw [hβEq] at h4 h7 h10 h11
                                                exact hJiter iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6
                                                  h7 h8 h9 h10 h11 hmU)
                                      · tactic =>
                                          have hs1 : curBs[jBV.toNat]'(by omega) = 1#8 :=
                                            Classical.byContradiction fun hc =>
                                              (by assumption : act = 0#32) |> fun h0 =>
                                                hact.mpr hc h0
                                          have hf0 : a jF = .fixed0 := by
                                            dsimp only [a, decodeAssign, jF]
                                            rw [← getElem_eq_getD curBs 0#8 (by omega) rfl, hs1]
                                            rfl
                                          have hcur0 : approxCycle steps βSw0 jF = 0 := by
                                            have hb := hbJBox jF; rw [hβEq] at hb
                                            dsimp only [B_a, leafBwenProb] at hb
                                            simp only [hf0, ↓reduceIte] at hb; grind
                                          have hset0 : setCoord (approxCycle steps βSw0) jF 0 =
                                              approxCycle steps βSw0 := by
                                            funext q; unfold setCoord
                                            by_cases hqj : q = jF
                                            · subst hqj; simp [hcur0]
                                            · simp [hqj]
                                          have htarg0 : B_a.coordTarget (approxCycle steps βSw0)
                                            jF =
                                              0 := leaf_ccd_fixed0_target Pl0 a jF hf0 _
                                          exact hJiter iJ maxDBV bJ rJ 0 mJ hbJL hrJL hbJF
                                            (by rw [hset0]; exact hβEq)
                                            (by dsimp only [B_a, leafBwenProb]; simp [hf0])
                                            (by dsimp only [B_a, leafBwenProb]; simp [hf0])
                                            (by rw [htarg0, show (0 : Rat) - 0 = 0 by grind,
                                              show (0 : Rat).abs = 0 by decide]
                                                exact l0CardEpsCoord_nonneg Rg hReg.1)
                                            hmdF Rat.le_refl
                                            (by rw [hcur0, show (0 : Rat) - 0 = 0 by grind,
                                              show (0 : Rat).abs = 0 by decide]; grind)
                                            (fun k => ⟨(hrJOk k).1, by
                                              rw [hset0]; exact Rat.le_trans (hrJOk k).2
                                                (l0CardDriftBound_mono Rg (Nat.le_succ _))⟩)
                                            hmJ
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  refine (hAfterActive _ ?_).2
                                  have h1z : (curBs[jBV.toNat]'(by omega)).setWidth 32 = 1#32 ↔
                                      curBs[jBV.toNat]'(by omega) = 1#8 :=
                                    bv8_zext32_eq_iff _ 1 (by decide)
                                  constructor <;> intro h
                                  · intro h1; apply h; rw [h1z.mpr h1]; decide
                                  · intro h0; apply h; refine h1z.mp ?_
                                    by_cases he :
                                        (curBs[jBV.toNat]'(by omega)).setWidth 32 = 1#32
                                    · exact he
                                    · exfalso
                                      have hb :
                                          ((curBs[jBV.toNat]'(by omega)).setWidth 32 !=
                                            (1 : BitVec 32)) = true := bne_iff_ne.mpr he
                                      rw [hb] at h0; exact absurd h0 (by decide)
                          · -- Exit `j < p` loop: `sw = sw + 1; if (max_delta < 1e-13) sw = max_sw;`
                            fstep
                            ftactic =>
                              have hjEq : jBV.toNat = P.p := by omega
                              rw [hjEq, List.take_of_length_le (by simp)] at hCoords
                              have hCyc := l0_card_cycle_contraction R_a hReg.1 hReg.2.1 hCoords
                                hAcc hbSBox hSBox (fun pre st suf hsp => (hSErr pre st suf hsp).1)
                              have hGeom : ∀ γ : RVec P.p, B_a.BoxFeas γ →
                                  B_a.obj (fun q => f64ValRat (bJ.getD q.val 0#64)) - B_a.obj γ ≤
                                    ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) (swBV.toNat + 1) *
                                      l0LeafH0 Rg +
                                      l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L) :=
                                fun γ hγ => by
                                  rw [hβEq]
                                  exact leaf_ccd_geom_step hReg.1 (hGapIn γ hγ) (hCyc.2 γ hγ)
                              have hSwNext : ∀ swN : BitVec 64, swN.toNat ≤ maxSw0BV.toNat →
                                  maxSw0BV.toNat - swN.toNat < maxSw0BV.toNat - swBV.toNat →
                                  ((∀ γ : RVec P.p, B_a.BoxFeas γ →
                                      B_a.obj (fun q => f64ValRat (bJ.getD q.val 0#64)) -
                                        B_a.obj γ ≤
                                        ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) swN.toNat *
                                          l0LeafH0 Rg +
                                          l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
                                    (swN = maxSw0BV ∧
                                      B_a.obj (fun q => f64ValRat (bJ.getD q.val 0#64)) -
                                        B_a.dualObj
                                          (B_a.res (fun q => f64ValRat (bJ.getD q.val 0#64))) ≤
                                          l0CardLeafStopGapEff Rg)) →
                                  True ∧ J (swN, ()) mJ := by
                                intro swN hle hlt hG
                                refine ⟨trivial, hJ (swN, ()) mJ ?_⟩; clear hJ
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact hlt
                                  · tactic => exact ⟨hle, bJ, rJ, hbJL, hrJL, hbJF, hbJBox, hG, hmJ⟩
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hlt13 := (fcmpLeaf_eq_rat_lt hmdF f64IsFinite_1e13).mp
                                      (by assumption)
                                    have hMove : ∀ pre st suf, steps = pre ++ st :: suf →
                                        (st.value - approxCycle pre βSw0 st.coord).abs ≤
                                          l0CardStopDeltaEff := fun pre st suf hsp => by
                                      have h1 := (hSErr pre st suf hsp).2
                                      have h2 := f64ValRat_1e13_le
                                      have h1uPos : (0 : Rat) < 1 - u64 := by
                                        have := u64_le_half; grind
                                      exact Classical.byContradiction fun hgt => by
                                        have := rat_mul_pos h1uPos (by grind :
                                          0 < (st.value - approxCycle pre βSw0 st.coord).abs -
                                            l0CardStopDeltaEff)
                                        grind
                                    have hStop :=
                                      l0_card_early_stop_dual_gap R_a hReg.1 hCoords hAcc
                                      hbSBox hSBox (fun pre st suf hsp => (hSErr pre st suf hsp).1)
                                      hMove
                                    exact (hSwNext maxSw0BV (Nat.le_refl _) (by omega)
                                      (Or.inr ⟨rfl, by rw [hβEq]; exact hStop⟩)).2
                                · tactic =>
                                    exact (hSwNext (swBV + 1) (by rw [hsw1]; omega)
                                      (by rw [hsw1]; omega)
                                      (Or.inl (fun γ hγ => by rw [hsw1]; exact hGeom γ hγ))).2
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        exact propC_leaf_ref_wp Rg P.p rfl rfl hVal (Nat.le_refl P.p) hbSL hrSL
                          hbSF hbSBox (finCount_le_card _) hmSw
                          fun jR iR rRef mRef hrRefL hrRefOk hmRef =>
                            hAfterRef jR iR rRef mRef hrRefL (fun k => ⟨(hrRefOk k).1,
                              (hrRefOk k).2.2⟩)
                              hmRef
                · -- Exit `sw < maxSw0BV` loop: `u = 0` skips prune!
                  ftactic =>
                    have hswEq : swBV.toNat = maxSw0BV.toNat := by omega
                    have hGapOut :
                        (∀ γ : RVec P.p, B_a.BoxFeas γ →
                            B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) - B_a.obj γ ≤
                              ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) maxSw0BV.toNat *
                                l0LeafH0 Rg +
                                l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
                          B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) -
                            B_a.dualObj (B_a.res (fun q => f64ValRat (bS.getD q.val 0#64))) ≤
                              l0CardLeafStopGapEff Rg := by
                      rcases hbSGap with h | ⟨_, h⟩
                      · rw [hswEq] at h; exact Or.inl h
                      · exact Or.inr h
                    sym =>
                      fstep
                      ftactic =>
                        have hEndP : True ∧ J (jSw, iSw, ()) mSw := by
                          refine ⟨trivial, hJ (jSw, iSw, ()) mSw ?_⟩; clear hJ
                          sym =>
                            fsteps_nogrp
                            · tactic => decide
                            · tactic =>
                                exact Or.inr ⟨rfl, bS, rS, hbSL, hrSL, hbSF, hbSBox, hGapOut, hmSw⟩
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          tactic => exact hEndP.2
          clear hJ
          sym =>
            fsteps_nogrp
            tactic => rfl
    · -- `phase = 1` exits phase loop -> `propC_tail_wp`!
      sym =>
        fsteps_nogrp
        tactic =>
          exact propC_tail_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
            rfl rfl rfl hM1 htolF htolMin hVal hassLen hnotZ hbPL htL hrPL hbPF hbPBox hmP
            fun b' t' r' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 hm' =>
              hQ b' t' r' m' h1 h2 h3 h4 h5 h6 h7
                ⟨fun q => f64ValRat (bP.getD q.val 0#64), hbPBox, h8, hbPGap, h9⟩ hm'

set_option maxRecDepth 2000 in
/-- **Completeness WP Proof for `bwen_l0_card_node_propose` at Complete Leaves (`<= std3`):** -/
public theorem bwen_l0_card_node_propose_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardNodeProposeCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_node_propose_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, uBV, sweepsBV, tolBV, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
      lam0Ws, betaCandWs, thetaCandWs, rCandWs, curBs, st0, R,
      hm, hVal, hReg, hu0, hM1, hSw1, hSwMax, htolF, htolFloor,
      hlamLen, hbLen, htLen, hrLen, hassLen, _hassLt, hleaf, hnotZ, hQ⟩
  subst hu0
  unfold Func.wp bwen_l0_card_node_propose_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htolMin : l0CardNudgeMinTol Rg < f64ValRat tolBV := by
    unfold l0CardCompleteFpFloor at htolFloor
    have hm' : l0CardNudgeMinTol Rg ≤
        max (2 * l0CardCompleteBase Rg M_lam0) (l0CardNudgeMinTol Rg) := by
      change _ ≤ if 2 * l0CardCompleteBase Rg M_lam0 ≤ l0CardNudgeMinTol Rg
        then l0CardNudgeMinTol Rg else 2 * l0CardCompleteBase Rg M_lam0
      split <;> grind
    grind
  have hmP0 := (propMem_iff_spec betaCandWs thetaCandWs rCandWs mem).mp hm
  clear hm; unfold PropMem at hmP0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) m1 =>
          j.toNat ≤ P.p ∧ ∃ b1 : List (BitVec 64), b1.length = P.p ∧
            (∀ q : Fin P.p, q.val < j.toNat → b1.getD q.val 0#64 = 0#64) ∧
            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs rCandWs R m1)
        (fun (j, ()) _ => P.p - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) m1 hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨Nat.zero_le _, betaCandWs, hbLen, fun _ h => by simp at h, hmP0⟩
      · rcases hinv1 with ⟨hjLe, b1, hb1L, hb1Z, hm1⟩
        unfold PropMem at hm1
        sym =>
          fsteps_nogrp
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
              rw [hj1]; omega
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
              refine ⟨by rw [hj1]; omega, b1.set j.toNat 0#64, by simp [hb1L], fun q hq => ?_,
                by unfold PropMem; framecalc⟩
              rw [hj1] at hq
              by_cases hqj : q.val = j.toNat
              · rw [hqj, getD_set_self b1 j.toNat 0#64 0#64 (by omega)]
              · rw [getD_set_ne b1 j.toNat q.val 0#64 0#64 hqj]; exact hb1Z q (by omega)
          · ftactic =>
              have hbAll0 : ∀ q : Fin P.p, b1.getD q.val 0#64 = 0#64 := fun q => hb1Z q (by omega)
              refine wp_loop_inv (ts := [i64])
                (fun (i, ()) m2 =>
                  i.toNat ≤ P.n ∧ ∃ r2 : List (BitVec 64), r2.length = P.n ∧
                    (∀ k : Fin P.n, k.val < i.toNat → r2.getD k.val 0#64 = pb.yWs.getD k.val 0#64) ∧
                    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs r2 R m2)
                (fun (i, ()) _ => P.n - i.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (i, ()) m2 hinv2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨Nat.zero_le _, rCandWs, hrLen, fun _ h => by simp at h, hm1⟩
              · rcases hinv2 with ⟨hiLe, r2, hr2L, hr2Y, hm2⟩
                unfold PropMem at hm2
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      rw [hi1]; omega
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      refine ⟨by rw [hi1]; omega, r2.set i.toNat (pb.yWs[i.toNat]'(by omega)),
                        by simp [hr2L], fun k hk => ?_, by unfold PropMem; framecalc⟩
                      rw [hi1] at hk
                      by_cases hki : k.val = i.toNat
                      · rw [hki, getD_set_self r2 i.toNat _ 0#64 (by omega),
                          getElem_eq_getD pb.yWs 0#64 (by omega) rfl]
                      · rw [getD_set_ne r2 i.toNat k.val _ 0#64 hki]
                        exact hr2Y k (by omega)
                  · fstep
                    ftactic =>
                      have hrAllY : ∀ k : Fin P.n, r2.getD k.val 0#64 = pb.yWs.getD k.val 0#64 :=
                        fun k => hr2Y k (by omega)
                      let swBV := sweepsBV &&& l0CardSweepMask
                      have hSwNe0 : swBV ≠ 0#64 := fun h => by
                        have h0 : swBV.toNat = 0 := by rw [h]; rfl
                        dsimp only [swBV] at h0; omega
                      have hSwLe : ¬((4294967296 : BitVec 64).toNat < swBV.toNat) := by
                        have h4g : (4294967296 : BitVec 64).toNat = 4294967296 := rfl
                        unfold l0CardMaxLeafIt at hSwMax; dsimp only [swBV]; omega
                      have hSw0 : ∀ sw0 : BitVec 64, sw0 = swBV → J (sw0, ()) m2 := by
                        intro sw0 h0; subst h0; refine hJ (swBV, ()) m2 ?_; clear hJ
                        sym =>
                          fstep
                          ftactic =>
                            have hSw1 : ∀ sw1 : BitVec 64, sw1 = swBV → J (sw1, ()) m2 := by
                              intro sw1 h1; subst h1; refine hJ (swBV, ()) m2 ?_; clear hJ
                              sym =>
                                fstep
                                ftactic =>
                                  have hSw2 : ∀ sw2 : BitVec 64, sw2 = swBV → J (sw2, ()) m2 := by
                                    intro sw2 h2; subst h2; refine hJ (swBV, ()) m2 ?_; clear hJ
                                    sym =>
                                      fstep
                                      ftactic =>
                                        have hNp : ∀ np : BitVec 64, np = 1#64 → J (np, ()) m2 := by
                                          intro np hnp; subst hnp
                                          exact hJ (1#64, ()) m2 (propC_phase_wp (hl0 := hl0)
                                            (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
                                            (M_lam0 := M_lam0) rfl rfl rfl hM1 rfl hSwMax htolF
                                            htolMin hVal hReg hassLen hleaf hnotZ hb1L htLen hr2L
                                            hbAll0 hrAllY hm2
                                            fun b' t' r' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' =>
                                              hQ b' t' r' m' h1 h2 h3
                                                ((propMem_iff_spec b' t' r' m').mpr hm') h4 h5 h6
                                                h7 h8)
                                        clear hJ
                                        sym => fsteps_nogrp; tactic => rfl
                                  clear hJ
                                  sym => fsteps_nogrp; tactic => rfl
                            clear hJ
                            sym => fsteps_nogrp; tactic => rfl
                      clear hJ
                      sym => fsteps_nogrp; tactic => rfl

#assert_std3 propC_leaf_ref_wp
#assert_std3 bwen_l0_card_node_propose_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeComp
