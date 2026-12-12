/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.DualAndScreen`: WP Proofs for `node_dual_lower` & `screen_node`

Verifies the dual lower bound and simultaneous node screening functions of
`bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`):
1. `bwen_l0_vsolv_node_dual_lower_wp`: certifies
   `L0NodeDualCert P lam0 (decodeAssign P.p assignBs) θ D_lo`.
2. `bwen_l0_vsolv_screen_node_wp`: certifies every newly `FIXED0` coordinate satisfies
   `cj + gap_hi < lam0 j` with `P.xtVec θ j * z ≤ P.penCoord j z + cj`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DualAndScreen

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem bwenCertOutMem_split_tmp (p : BitVec 64) (s : BwenCertOutStruct) :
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
  rw [show p + 32#64 + 8#64 = p + 40#64 by bv_omega, sep_emp]
  ac_rfl

private theorem dot_eq_prob_y {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i)
    {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]

private theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl

private theorem dot_col_eq_xtVec {P : UnifiedProb} {xWs thetaWs : List (BitVec 64)}
    {j : Fin P.p} {n' : Nat} (heq : n' = P.n)
    (hx : ∀ i : Fin P.n, f64ValRat (xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j) :
    dot (fun i : Fin n' => f64ValRat (((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
    P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) j := by
  subst heq
  unfold dot UnifiedProb.xtVec UnifiedProb.col
  refine finSum_congr fun i => ?_
  dsimp only
  have hget : ((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64 =
      xWs.getD (j.val * P.n + i.val) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      i.isLt, ↓reduceIte]
  rw [hget, hx i]

private theorem array64_col_extract {pX : BitVec 64} {xWs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xWs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (hn : n ≤ bwenMaxDim) (hp : p ≤ l0VsolvMaxP) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (array64 pX xWs ⋆ R) m) :
    ∃ Rcol, (array64 (pX + jBV * nBV * 8#64)
      ((xWs.drop (jBV.toNat * n)).take n) ⋆ Rcol) m := by
  have hjn_le : jBV.toNat * n ≤ xWs.length := by
    rw [hlen]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left n (Nat.le_of_lt hj)
  have hjn_n_le : jBV.toNat * n + n ≤ xWs.length := by
    rw [hlen]
    have h1 : jBV.toNat * n + n = (jBV.toNat + 1) * n := (Nat.succ_mul jBV.toNat n).symm
    rw [h1, Nat.mul_comm n p]
    exact Nat.mul_le_mul_right n hj
  have haddr : pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = pX + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold bwenMaxDim at hn; unfold l0VsolvMaxP at hp
    have hjn_lt : jBV.toNat * n < 2 ^ 35 := by
      have : jBV.toNat * n ≤ 4096 * 1048576 := Nat.mul_le_mul (by omega) hn
      omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at pX xWs (jBV.toNat * n) hjn_le] at hm
  rw [array64_split_at (pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
    (xWs.drop (jBV.toNat * n)) n (by simp; omega)] at hm
  rw [haddr] at hm
  exact ⟨array64 pX (xWs.take (jBV.toNat * n)) ⋆
    array64 (pX + jBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
      ((xWs.drop (jBV.toNat * n)).drop n) ⋆ R, sep_cast hm (by ac_rfl)⟩

private theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]
  omega

private theorem rangeSum_congr_lt {p k : Nat} {f g : Fin p → Rat}
    (h : ∀ i : Fin p, i.val < k → f i = g i) :
    rangeSum 0 k f = rangeSum 0 k g := by
  unfold rangeSum
  refine finSum_congr fun i => ?_
  by_cases hi : i.val < k
  · simp only [Nat.zero_le, hi, and_self, ↓reduceIte]; exact h i hi
  · simp [hi]

private theorem rangeSum_full {p : Nat} (f : Fin p → Rat) :
    rangeSum 0 p f = finSum f := by
  unfold rangeSum
  exact finSum_congr fun k => by
    have hk : 0 ≤ k.val ∧ k.val < p := ⟨Nat.zero_le _, k.isLt⟩
    simp [hk]

private def NdlExpMem (probPtr lam0Ptr assignPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (lam0Ws thetaWs : List (BitVec 64)) (assignBs : List (BitVec 8))
    (outS : BwenCertOutStruct) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
    array64 thetaPtr thetaWs ⋆
    array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
      outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
    Rrest

private c0_subexpr! ndlLoopSub from bwen_l0_vsolv_node_dual_lower_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_call "iv_dot_f64", callSkip 1,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_call "f64_mul_hi", callSkip 1,
   to_call "f64_sub_lo", callSkip 1, to_jnz 1, jnzT]

/-! ## 1. `bwen_l0_vsolv_node_dual_lower_wp` -/

set_option maxHeartbeats 400000 in
private theorem ndl_loop_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    {probPtr lam0Ptr assignPtr thetaPtr outPtr nBV pBV dualFitLo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {lam0 : Fin P.p → Rat} {lam0Ws thetaWs : List (BitVec 64)}
    {assignBs : List (BitVec 8)} {out2 : BwenCertOutStruct} {R Rrest : Mem 64 → Prop}
    {m2 : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hassLen : P.p ≤ assignBs.length)
    (_hassLt : assignBs.length < 2 ^ 58)
    (hthetaLen : thetaWs.length = P.n)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hThetaFin : ∀ k : Fin P.n, f64IsFinite (thetaWs.getD k.val 0#64) = true)
    (hDualFitLe : f64ValRat dualFitLo ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)))
    (hProbEq : ∀ (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs outS Rrest m0)
    (hRetErr : ∀ (outS : BwenCertOutStruct) (e d : BitVec 64) (m0 : Mem 64),
      NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs
        { outS with D_lo := d, errCode := e } Rrest m0 → Q (false, ()) m0)
    (hm2Exp : NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
      assignBs out2 Rrest m2)
    (hQ : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out' ⋆ R) m' →
      (ok = true →
        f64IsFinite out'.D_lo = true ∧
        (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
        L0NodeDualCert P lam0 (decodeAssign P.p assignBs)
          (fun i => f64ValRat (thetaWs.getD i.val 0#64)) (f64ValRat out'.D_lo)) →
      Q (ok, ()) m') :
    wp Γ Q X (ndlLoopSub probPtr lam0Ptr assignPtr thetaPtr outPtr nBV pBV dualFitLo) m2 := by
  subst hnBV hpBV
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let assign := decodeAssign P.p assignBs
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hthetaLenPs : thetaWs.length = ps.n.toNat := by omega
  have hlamLenPs : lam0Ws.length = ps.p.toNat := by omega
  have hassLenPs : ps.p.toNat ≤ assignBs.length := by omega
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j :=
    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold ndlLoopSub
  -- Loop 2: `(fixed_lam0_lo, conj_hi, j)` = `[f64, f64, i64]`
  refine wp_loop_inv (ts := [f64, f64, i64])
    (fun (flLo, cjHi, j, ()) mL =>
      j.toNat ≤ P.p ∧ f64IsFinite flLo = true ∧ f64IsFinite cjHi = true ∧
      (∃ outL : BwenCertOutStruct,
        NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
          assignBs outL Rrest mL) ∧
      ∃ C : Fin P.p → Rat,
        (∀ k : Fin P.p, k.val < j.toNat → assign k ≠ .fixed0 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            P.xtVec θ k * z ≤ P.penCoord k z + C k) ∧
        f64ValRat flLo ≤
          rangeSum 0 j.toNat (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) ∧
        rangeSum 0 j.toNat (fun k : Fin P.p =>
          match assign k with
          | .fixed0 => 0
          | .fixed1 => C k
          | .undec => max 0 (C k - lam0 k)) ≤ f64ValRat cjHi)
    (fun (_, _, j, ()) _ => P.p - j.toNat)
    (fun Jt hJt => ?_) (fun Jt (flLo, cjHi, j, ()) mL hinvL ihL => ?_)
  · sym =>
      fsteps
      tactic =>
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero, ⟨out2, hm2Exp⟩,
          fun _ => 0, fun _ h => by simp at h, ?_, ?_⟩
        · rw [hz0]; unfold rangeSum
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
          exact Rat.le_refl
        · rw [hz0]; unfold rangeSum
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
          exact Rat.le_refl
  · rcases hinvL with ⟨hjLe, hFlF, hCjF, ⟨outL, hmL⟩, C, hC, hFlLe, hCjGe⟩
    unfold NdlExpMem at hmL
    sym =>
      fsteps_nogrp
      · -- `j < p`: step into `if (st != L0_VSOLV_FIXED0)` join block `J`
        fstep
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
          have hJloop : ∀ (flN cjN : BitVec 64) (outN : BwenCertOutStruct)
              (C' : Fin P.p → Rat) (mN : Mem 64),
              f64IsFinite flN = true → f64IsFinite cjN = true →
              NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
                assignBs outN Rrest mN →
              (∀ k : Fin P.p, k.val < j.toNat + 1 → assign k ≠ .fixed0 →
                ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                  P.xtVec θ k * z ≤ P.penCoord k z + C' k) →
              f64ValRat flN ≤
                rangeSum 0 (j.toNat + 1)
                  (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) →
              rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                match assign k with
                | .fixed0 => 0
                | .fixed1 => C' k
                | .undec => max 0 (C' k - lam0 k)) ≤ f64ValRat cjN →
              J (flN, cjN, ()) mN := by
            intro flN cjN outN C' mN hFlN hCjN hmN hCN hFlNLe hCjNGe
            apply hJ (flN, cjN, ()) mN
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic =>
                  exact ⟨by rw [hj1]; omega, hFlN, hCjN, ⟨outN, hmN⟩, C',
                    by rw [hj1]; exact hCN, by rw [hj1]; exact hFlNLe,
                    by rw [hj1]; exact hCjNGe⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `st != L0_VSOLV_FIXED0`
              ftactic =>
                have hstE : assignBs[j.toNat]'(by omega) = assignBs.getD j.toNat 0#8 :=
                  getElem_eq_getD assignBs 0#8 (by omega) rfl
                have hstNe1 : assignBs[j.toNat]'(by omega) ≠ 1#8 := by
                  have hne32 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) ≠ 1#32 :=
                    by assumption
                  intro h1; apply hne32; rw [h1]; decide
                have hmDotJ :
                    (cell64 (outPtr + 32#64) outL.tmp_lo ⋆
                     cell64 (outPtr + 40#64) outL.tmp_hi ⋆
                     (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                      (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                       array64 (outPtr + 48#64)
                         [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R)) mL := by
                  have h1 := (hProbEq outL mL).mpr hmL
                  rw [bwenCertOutMem_split_tmp] at h1
                  exact sep_cast h1 (by ac_rfl)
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
                    sep_cast hmR (by ac_rfl)⟩⟩
                  unfold ProbMem at hmR
                  exact array64_col_extract hXLen hjLt hPn hPnMax hPpMax
                    (BwenProbMem probPtr ps ⋆ array64 ps.pY pb.yWs ⋆
                      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                      array64 ps.pHi pb.hiWs ⋆
                      (if ps.nGroups = 0#64 then emp
                       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                            array64 ps.pGroupW pb.gWws) ⋆
                      array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                      array64 thetaPtr thetaWs ⋆
                      (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                       array64 (outPtr + 48#64)
                         [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R)
                    (sep_cast hmR (by ac_rfl))
                refine head_wp_call
                  (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                    outPtr + 32#64, outPtr + 40#64, ())) rfl
                  (hDot (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                    outPtr + 32#64, outPtr + 40#64, ()) mL _ X
                    ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
                      outL.tmp_lo, outL.tmp_hi, _, hmDotJ, hColT,
                      by rw [col_take_len hXLen hjLt, hPn],
                      by omega, by unfold bwenMaxDim at hPnMax; omega,
                      fun okDj loJ hiJ mJ hmJ hokDj => ?_⟩)
                let outJ : BwenCertOutStruct := { outL with tmp_lo := loJ, tmp_hi := hiJ }
                have hmJExp := (hProbEq outJ mJ).mp (by
                  rw [bwenCertOutMem_split_tmp]; exact sep_cast hmJ (by ac_rfl))
                clear hmJ; unfold NdlExpMem at hmJExp
                cases okDj
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      refine hRetErr outJ bwenErrDualInfeas ivNInfBits _ ?_
                      unfold NdlExpMem; dsimp only [bwenErrDualInfeas, ivNInfBits]; framecalc
                obtain ⟨hloJF, hhiJF, _, hxtLo, hxtHi⟩ := hokDj rfl
                rw [dot_col_eq_xtVec (j := ⟨j.toNat, hjLt⟩) hPn
                  (fun i => (hXVal i ⟨j.toNat, hjLt⟩).2)] at hxtLo hxtHi
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (probPtr, j, loJ, hiJ, ())) rfl
                      (hCoord (probPtr, j, loJ, hiJ, ()) mJ _ X
                        ⟨ps, pb, P,
                          array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                            array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outJ ⋆ R,
                          sep_cast ((hProbEq outJ mJ).mpr hmJExp) (by ac_rfl),
                          hVal, hjLt, fun cj hcjSpec => ?_⟩)
                    sym =>
                      fsteps_nogrp
                      · -- finite `cj`
                        fstep
                        ftactic =>
                          have hcjF : f64IsFinite cj = true :=
                            (f64IsFinite_iff_expMask _).mpr (by assumption)
                          have hcjBound : ∀ z : Rat,
                              loSat (P.lo ⟨j.toNat, hjLt⟩) z → hiSat (P.hi ⟨j.toNat, hjLt⟩) z →
                              P.xtVec θ ⟨j.toNat, hjLt⟩ * z ≤
                                P.penCoord ⟨j.toNat, hjLt⟩ z + f64ValRat cj :=
                            fun z hlo hhi =>
                              (hcjSpec hcjF).2.2 (P.xtVec θ ⟨j.toNat, hjLt⟩) z hxtLo hxtHi hlo hhi
                          let C' : Fin P.p → Rat := fun k =>
                            if k.val = j.toNat then f64ValRat cj else C k
                          have hC' : ∀ k : Fin P.p, k.val < j.toNat + 1 → assign k ≠ .fixed0 →
                              ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                                P.xtVec θ k * z ≤ P.penCoord k z + C' k := by
                            intro k hk hkne z hlo hhi; dsimp only [C']
                            by_cases hkj : k.val = j.toNat
                            · simp only [hkj, ↓reduceIte]
                              have hkeq : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                              subst hkeq; exact hcjBound z hlo hhi
                            · simp only [hkj, ↓reduceIte]
                              exact hC k (by omega) hkne z hlo hhi
                          have hcg : rangeSum 0 j.toNat (fun k : Fin P.p =>
                              match assign k with
                              | .fixed0 => 0
                              | .fixed1 => C' k
                              | .undec => max 0 (C' k - lam0 k)) =
                            rangeSum 0 j.toNat (fun k : Fin P.p =>
                              match assign k with
                              | .fixed0 => 0
                              | .fixed1 => C k
                              | .undec => max 0 (C k - lam0 k)) :=
                            rangeSum_congr_lt fun k hk => by
                              dsimp only [C']; have hne : k.val ≠ j.toNat := by omega
                              simp only [hne, ↓reduceIte]
                          have hlamE : lam0Ws[j.toNat]'(by omega) = lam0Ws.getD j.toNat 0#64 :=
                            getElem_eq_getD lam0Ws 0#64 (by omega) rfl
                          have hlamV : f64ValRat (lam0Ws[j.toNat]'(by omega)) =
                              lam0 ⟨j.toNat, hjLt⟩ := by
                            rw [hlamE]; exact (hlamVal ⟨j.toNat, hjLt⟩).2
                          have hJfin : ∀ (flN cjN : BitVec 64),
                              (f64IsFinite flN = true → f64ValRat flN ≤
                                rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                                  if assign k = .fixed1 then lam0 k else 0)) →
                              (f64IsFinite cjN = true →
                                rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                                  match assign k with
                                  | .fixed0 => 0
                                  | .fixed1 => C' k
                                  | .undec => max 0 (C' k - lam0 k)) ≤ f64ValRat cjN) →
                              J (flN, cjN, ()) mJ := by
                            intro flN cjN hFlB hCjB
                            apply hJ (flN, cjN, ()) mJ
                            sym =>
                              fsteps_nogrp
                              fstep
                              ftactic =>
                                have hJerr : J () mJ := by
                                  apply hJ () mJ
                                  sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      refine hRetErr outJ bwenErrDualNonfin ivNInfBits _ ?_
                                      unfold NdlExpMem
                                      dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc
                                clear hJ
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    have h1F : f64IsFinite flN = true :=
                                      (f64IsFinite_iff_expMask _).mpr (by assumption)
                                    have h2F : f64IsFinite cjN = true :=
                                      (f64IsFinite_iff_expMask _).mpr (by assumption)
                                    exact hJloop flN cjN outJ C' mJ h1F h2F hmJExp hC'
                                      (hFlB h1F) (hCjB h2F)
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            · -- `st == L0_VSOLV_FIXED1` (2#8)
                              fcall hAddLo; rename_i flNew hFlAdd
                              fsteps_nogrp
                              fcall hAddHi; rename_i cjNew hCjAdd
                              fsteps_nogrp
                              · tactic =>
                                  have h232 : BitVec.setWidth 32
                                      (assignBs[j.toNat]'(by omega)) = 2#32 := by assumption
                                  have ha1 : assign ⟨j.toNat, hjLt⟩ = .fixed1 := by
                                    dsimp only [assign, decodeAssign, decodeNodeState]
                                    rw [← hstE, show assignBs[j.toNat]'(by omega) = 2#8 by bv_omega]
                                    rfl
                                  intro hF; obtain ⟨_, _, hSt⟩ := hFlAdd hF
                                  rw [rangeSum_step (Nat.zero_le _) hjLt]
                                  simp only [ha1, ↓reduceIte]; rw [hlamV] at hSt; grind
                              · tactic =>
                                  have h232 : BitVec.setWidth 32
                                      (assignBs[j.toNat]'(by omega)) = 2#32 := by assumption
                                  have ha1 : assign ⟨j.toNat, hjLt⟩ = .fixed1 := by
                                    dsimp only [assign, decodeAssign, decodeNodeState]
                                    rw [← hstE, show assignBs[j.toNat]'(by omega) = 2#8 by bv_omega]
                                    rfl
                                  intro hF; obtain ⟨_, _, hSt⟩ := hCjAdd hF
                                  rw [rangeSum_step (Nat.zero_le _) hjLt, hcg]
                                  simp only [ha1, C', ↓reduceIte]; grind
                            · -- `st == L0_VSOLV_UNDEC`
                              fcall hSubHi; rename_i diffHi hDiffSub
                              fsteps_nogrp
                              · -- finite `diff_hi`
                                fstep
                                ftactic =>
                                  have hDiffF : f64IsFinite diffHi = true :=
                                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                                  have hstNe2 : assignBs[j.toNat]'(by omega) ≠ 2#8 := by
                                    have hne32 : BitVec.setWidth 32
                                        (assignBs[j.toNat]'(by omega)) ≠ 2#32 := by assumption
                                    intro h2; apply hne32; rw [h2]; decide
                                  have haU : assign ⟨j.toNat, hjLt⟩ = .undec := by
                                    dsimp only [assign, decodeAssign, decodeNodeState]
                                    rw [← hstE]; simp [hstNe1, hstNe2]
                                  obtain ⟨_, _, hDS⟩ := hDiffSub hDiffF
                                  have hJdiff : ∀ cjN : BitVec 64,
                                      (f64IsFinite cjN = true →
                                        rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                                          match assign k with
                                          | .fixed0 => 0
                                          | .fixed1 => C' k
                                          | .undec => max 0 (C' k - lam0 k)) ≤ f64ValRat cjN) →
                                      J (cjN, ()) mJ := by
                                    intro cjN hCjN
                                    apply hJ (cjN, ()) mJ
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          intro _; rw [rangeSum_step (Nat.zero_le _) hjLt]
                                          simp only [haU]; grind
                                      · tactic => exact hCjN
                                  clear hJ
                                  sym =>
                                    fsteps_nogrp
                                    · -- `diff_hi > 0.0`
                                      fcall hAddHi; rename_i cjNew hCjAdd
                                      fsteps_nogrp
                                      tactic =>
                                        intro hF; obtain ⟨_, _, hSt⟩ := hCjAdd hF
                                        rw [rangeSum_step (Nat.zero_le _) hjLt, hcg]
                                        simp only [haU, C', ↓reduceIte]; rw [hlamV] at hDS
                                        have hDP : 0 < f64ValRat diffHi :=
                                          (fcmpLeaf_gt_zero_iff hDiffF).mp (by assumption)
                                        change _ + (if (0 : Rat) ≤ _ then _ else 0) ≤ _
                                        split <;> grind
                                    · -- `!(diff_hi > 0.0)`
                                      tactic =>
                                        intro _
                                        have hDL : f64ValRat diffHi ≤ 0 := by
                                          have hng : fcmpLeaf .gt .d diffHi 0#64 = false :=
                                            by assumption
                                          by_cases h : f64ValRat diffHi ≤ 0
                                          · exact h
                                          · exfalso
                                            have := (fcmpLeaf_gt_zero_iff hDiffF).mpr (by grind)
                                            rw [this] at hng; cases hng
                                        rw [rangeSum_step (Nat.zero_le _) hjLt, hcg]
                                        simp only [haU, C', ↓reduceIte]; rw [hlamV] at hDS
                                        change _ + (if (0 : Rat) ≤ _ then _ else 0) ≤ _
                                        split <;> grind
                              · -- non-finite `diff_hi`
                                tactic =>
                                  refine hRetErr outJ bwenErrDualNonfin ivNInfBits _ ?_
                                  unfold NdlExpMem
                                  dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc
                      · -- non-finite `cj` -> fail closed
                        tactic =>
                          refine hRetErr outJ bwenErrDualInfeas ivNInfBits _ ?_
                          unfold NdlExpMem
                          dsimp only [bwenErrDualInfeas, ivNInfBits]; framecalc
            · -- `st == L0_VSOLV_FIXED0` (1#8) -> skip!
              tactic =>
                have hstE : assignBs[j.toNat]'(by omega) = assignBs.getD j.toNat 0#8 :=
                  getElem_eq_getD assignBs 0#8 (by omega) rfl
                have h132 : BitVec.setWidth 32 (assignBs[j.toNat]'(by omega)) = 1#32 :=
                  by assumption
                have ha0 : assign ⟨j.toNat, hjLt⟩ = .fixed0 := by
                  dsimp only [assign, decodeAssign, decodeNodeState]
                  rw [← hstE, show assignBs[j.toNat]'(by omega) = 1#8 by bv_omega]; rfl
                refine hJloop flLo cjHi outL C mL hFlF hCjF hmL ?_ ?_ ?_
                · intro k hk hkne z hlo hhi
                  by_cases hkj : k.val = j.toNat
                  · exfalso; apply hkne
                    have hkeq : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj; subst hkeq; exact ha0
                  · exact hC k (by omega) hkne z hlo hhi
                · rw [rangeSum_step (Nat.zero_le _) hjLt]; simp only [ha0]; grind
                · rw [rangeSum_step (Nat.zero_le _) hjLt]; simp only [ha0]; grind
      · -- Exit Loop 2 (`j = p`)
        fcall hAddLo; rename_i baseLo hBaseAdd
        fsteps_nogrp
        fcall hSubLo; rename_i dLo hDSub
        fsteps_nogrp
        · -- finite `D_lo` -> certified!
          tactic =>
            have hDLoF : f64IsFinite dLo = true :=
              (f64IsFinite_iff_expMask _).mpr (by assumption)
            obtain ⟨hBaseF, _, hDSubLe⟩ := hDSub hDLoF
            obtain ⟨_, _, hBaseAddLe⟩ := hBaseAdd hBaseF
            have hjEq : j.toNat = P.p := by omega
            rw [hjEq, rangeSum_full] at hFlLe hCjGe
            have hLinD : ∀ (d b df fl cj fit s1 s2 : Rat),
                d ≤ b - cj → b ≤ df + fl → df ≤ fit → fl ≤ s1 → s2 ≤ cj →
                d ≤ fit + s1 - s2 :=
              fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by grind
            let outOk : BwenCertOutStruct := { outL with D_lo := dLo }
            refine hQ true outOk _ ((hProbEq outOk _).mpr (by unfold NdlExpMem; framecalc))
              (fun _ => ⟨hDLoF, hThetaFin, C,
                fun k hkne z hlo hhi => hC k (by omega) hkne z hlo hhi,
                hLinD _ _ _ _ _ _ _ _ hDSubLe hBaseAddLe hDualFitLe hFlLe hCjGe⟩)
        · -- non-finite `D_lo` -> fail closed
          tactic =>
            refine hRetErr outL bwenErrDualNonfin ivNInfBits _ ?_
            unfold NdlExpMem; dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc

set_option maxHeartbeats 400000 in
public theorem bwen_l0_vsolv_node_dual_lower_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec) :
    ∀ xs m Q X, bwenL0VsolvNodeDualLowerSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_node_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, assignPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, thetaWs, assignBs, out0, R, hm, hVal, hL0Val,
      hlamLen, hassLen, hassLt, hthetaLen, hlamVal, hQ⟩
  unfold Func.wp bwen_l0_vsolv_node_dual_lower_body
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hthetaLenPs : thetaWs.length = ps.n.toNat := by omega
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
      NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs
        assignBs outS Rrest m0 := by
    intro outS m0
    unfold NdlExpMem ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
      BwenCertOutStruct.toWords
    dsimp only [Rrest]
    constructor <;> intro h <;> exact sep_cast h (by ac_rfl)
  have hRetErr : ∀ (outS : BwenCertOutStruct) (e d : BitVec 64) (m0 : Mem 64),
      NdlExpMem probPtr lam0Ptr assignPtr thetaPtr outPtr ps lam0Ws thetaWs assignBs
        { outS with D_lo := d, errCode := e } Rrest m0 →
      Q (false, ()) m0 := by
    intro outS e d m0 hmErr
    let outE : BwenCertOutStruct := { outS with D_lo := d, errCode := e }
    exact hQ false outE m0 ((hProbEq outE m0).mpr hmErr) (fun h => nomatch h)
  have hm0 := (hProbEq out0 mem).mp hm
  clear hm; unfold NdlExpMem at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: verify finiteness of `theta[0..n)`
      refine wp_loop_inv_same (ts := [i64])
        (fun (i, ()) => i.toNat ≤ P.n ∧
          ∀ k : Fin P.n, k.val < i.toNat → f64IsFinite (thetaWs.getD k.val 0#64) = true)
        (fun (i, ()) => P.n - i.toNat)
        (fun Jt hJt => ?_) (fun Jt (i, ()) hinvT ihT => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
      · rcases hinvT with ⟨hiLe, htf⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
              rw [hi1]; omega
          · tactic =>
              have hiLt : i.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
              refine ⟨by rw [hi1]; omega, fun k hk => ?_⟩
              rw [hi1] at hk
              by_cases hki : k.val = i.toNat
              · have hge : thetaWs[i.toNat]'(by omega) = thetaWs.getD k.val 0#64 :=
                  getElem_eq_getD thetaWs 0#64 (by omega) hki.symm
                rw [← hge]
                exact (f64IsFinite_iff_expMask _).mpr (by assumption)
              · exact htf k (by omega)
          · tactic =>
              refine hRetErr out0 bwenErrDualNonfin ivNInfBits _ ?_
              unfold NdlExpMem; dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc
          · ftactic =>
              have hThetaFin : ∀ k : Fin P.n, f64IsFinite (thetaWs.getD k.val 0#64) = true :=
                fun k => htf k (by omega)
              have hmDot :
                  (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                     array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                     (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                      array64 (outPtr + 48#64)
                        [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R)) mem := by
                have hm := (hProbEq out0 mem).mpr hm0
                rw [bwenCertOutMem_split_tmp] at hm
                exact sep_cast hm (by ac_rfl)
              have hYT : ∀ mR,
                  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                    array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                    (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                     array64 (outPtr + 48#64)
                       [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R) mR →
                  (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧
                  (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := by
                intro mR hmR
                refine ⟨?_, ⟨ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                    array (t := i8) assignPtr assignBs ⋆
                    (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                     array64 (outPtr + 48#64)
                       [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R,
                  sep_cast hmR (by ac_rfl)⟩⟩
                unfold ProbMem at hmR
                exact ⟨BwenProbMem probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    (if ps.nGroups = 0#64 then emp
                     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                          array64 ps.pGroupW pb.gWws) ⋆
                    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                    array64 thetaPtr thetaWs ⋆
                    (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                     array64 (outPtr + 48#64)
                       [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R,
                  sep_cast hmR (by ac_rfl)⟩
              refine head_wp_call
                (vs := (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                (hDot (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
                  ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, _, hmDot, hYT,
                    by omega, by omega, by unfold bwenMaxDim at hPnMax; omega,
                    fun okDot lo1 hi1 m1 hm1 hokDot => ?_⟩)
              let out1 : BwenCertOutStruct := { out0 with tmp_lo := lo1, tmp_hi := hi1 }
              have hm1Exp := (hProbEq out1 m1).mp (by
                rw [bwenCertOutMem_split_tmp]; exact sep_cast hm1 (by ac_rfl))
              clear hm1; unfold NdlExpMem at hm1Exp
              cases okDot
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    refine hRetErr out1 bwenErrDualNonfin ivNInfBits _ ?_
                    unfold NdlExpMem; dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc
              obtain ⟨hlo1F, _, _, hytLe, _⟩ := hokDot rfl
              rw [dot_eq_prob_y (fun i => (hYVal i).2) hPn] at hytLe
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
                    rw [bwenCertOutMem_split_tmp] at hm1'
                    exact sep_cast hm1' (by ac_rfl)
                  refine head_wp_call
                    (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                    (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
                      ⟨thetaWs, out1.tmp_lo, out1.tmp_hi, _, hmNorm,
                        by omega, by unfold bwenMaxDim at hPnMax; omega,
                        fun okNorm lo2 hi2 m2 hm2 hokNorm => ?_⟩)
                  let out2 : BwenCertOutStruct := { out1 with tmp_lo := lo2, tmp_hi := hi2 }
                  have hm2Exp := (hProbEq out2 m2).mp (by
                    rw [bwenCertOutMem_split_tmp]; exact sep_cast hm2 (by ac_rfl))
                  clear hm2; unfold NdlExpMem at hm2Exp
                  cases okNorm
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        refine hRetErr out2 bwenErrDualNonfin ivNInfBits _ ?_
                        unfold NdlExpMem; dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc
                  obtain ⟨_, hhi2F, _, _, _, httGe⟩ := hokNorm rfl
                  rw [normSq_congr_dim hPn thetaWs] at httGe
                  sym =>
                    fsteps_nogrp
                    fcall hMulHi; rename_i halfTt hHalfTt
                    fsteps_nogrp
                    fcall hSubLo; rename_i dualFitLo hDualFitLo
                    fsteps_nogrp
                    · -- finite `dual_fit_lo` -> Loop 2 over `j < p`
                      ftactic =>
                        have hDualFitF : f64IsFinite dualFitLo = true :=
                          (f64IsFinite_iff_expMask _).mpr (by assumption)
                        obtain ⟨_, hHalfF, hFitSub⟩ := hDualFitLo hDualFitF
                        obtain ⟨_, _, hHalfLe⟩ := hHalfTt hHalfF
                        have hHalfVal : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 :=
                          f64ValRat_half
                        have hDualFitLe : f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ := by
                          rw [hHalfVal] at hHalfLe; grind
                        fsplit_wp (ndl_loop_wp Γ hAddLo hAddHi hSubLo hSubHi hDot hCoord
                          rfl rfl hVal hL0Val hlamLen hassLen hassLt hthetaLen hlamVal hThetaFin
                          hDualFitLe hProbEq hRetErr hm2Exp hQ)
                    · -- non-finite `dual_fit_lo` -> fail closed
                      tactic =>
                        refine hRetErr out2 bwenErrDualNonfin ivNInfBits _ ?_
                        unfold NdlExpMem; dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc

/-! ## 2. `bwen_l0_vsolv_screen_node_wp` -/

set_option maxHeartbeats 400000 in
public theorem bwen_l0_vsolv_screen_node_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec) :
    ∀ xs m Q X, bwenL0VsolvScreenNodeSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_screen_node_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, assignPtr, thetaPtr, gapHi, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, thetaWs, assignBs, out0, R, hm, hVal, hL0Val,
      hlamLen, hassLen, hassLt, hthetaLen, hlamVal, hQ⟩
  unfold Func.wp bwen_l0_vsolv_screen_node_body
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let a0 := decodeAssign P.p assignBs
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hlamLenPs : lam0Ws.length = ps.p.toNat := by omega
  have hassLenPs : ps.p.toNat ≤ assignBs.length := by omega
  have hthetaLenPs : thetaWs.length = ps.n.toNat := by omega
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j :=
    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Rrest : Mem 64 → Prop :=
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R
  have hProbEq : ∀ (aBs : List (BitVec 8)) (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr aBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aBs ⋆
        array64 thetaPtr thetaWs ⋆
        array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
          outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
        Rrest) m0 := by
    intro aBs outS m0
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
    dsimp only [Rrest]
    constructor <;> intro h <;> exact sep_cast h (by ac_rfl)
  have hm0 := (hProbEq assignBs out0 mem).mp hm
  clear hm
  sym =>
    fsteps_nogrp
    · -- `gap_hi` finite and `>= 0.0` -> loop `j < p`
      ftactic =>
        have hGapF : f64IsFinite gapHi = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
        have hGapNN : 0 ≤ f64ValRat gapHi := (fcmpLeaf_ge_zero_iff hGapF).mp (by assumption)
        refine wp_loop_inv (ts := [i64, i64])
          (fun (fixed, j, ()) mL =>
            j.toNat ≤ P.p ∧
            ∃ (aBs : List (BitVec 8)) (outL : BwenCertOutStruct),
              aBs.length = assignBs.length ∧
              (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aBs ⋆
                array64 thetaPtr thetaWs ⋆
                array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
                  outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
                Rrest) mL ∧
              ∀ k : Fin P.p,
                decodeAssign P.p aBs k = a0 k ∨
                (a0 k = .undec ∧ decodeAssign P.p aBs k = .fixed0 ∧
                  f64IsFinite gapHi = true ∧ 0 ≤ f64ValRat gapHi ∧
                  ∃ cj : Rat,
                    (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                      P.xtVec θ k * z ≤ P.penCoord k z + cj) ∧
                    cj + f64ValRat gapHi < lam0 k))
          (fun (_, j, ()) _ => P.p - j.toNat)
          (fun Jt hJt => ?_) (fun Jt (fixed, j, ()) mL hinvL ihL => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨Nat.zero_le _, assignBs, out0, rfl, hm0, fun _ => Or.inl rfl⟩
        · rcases hinvL with ⟨hjLe, aBs, outL, haLen, hmL, hSound⟩
          sym =>
            fsteps_nogrp
            · -- `j < p`: step into `if (assign[j] == 0)` join block `J`
              fstep
              ftactic =>
                have hjLt : j.toNat < P.p := by omega
                have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
                have hJstep : ∀ (fxN : BitVec 64) (aBsN : List (BitVec 8))
                    (outN : BwenCertOutStruct) (mN : Mem 64),
                    aBsN.length = assignBs.length →
                    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                      array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aBsN ⋆
                      array64 thetaPtr thetaWs ⋆
                      array64 outPtr [outN.D_lo, outN.P_hi, outN.gap_hi, outN.rad_hi,
                        outN.tmp_lo, outN.tmp_hi, outN.certified, outN.screenedCount,
                        outN.errCode] ⋆
                      Rrest) mN →
                    (∀ k : Fin P.p,
                      decodeAssign P.p aBsN k = a0 k ∨
                      (a0 k = .undec ∧ decodeAssign P.p aBsN k = .fixed0 ∧
                        f64IsFinite gapHi = true ∧ 0 ≤ f64ValRat gapHi ∧
                        ∃ cj : Rat,
                          (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                            P.xtVec θ k * z ≤ P.penCoord k z + cj) ∧
                          cj + f64ValRat gapHi < lam0 k)) →
                    J (fxN, ()) mN := by
                  intro fxN aBsN outN mN haLN hmN hSN
                  apply hJ (fxN, ()) mN
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hj1]; omega
                    · tactic => exact ⟨by rw [hj1]; omega, aBsN, outN, haLN, hmN, hSN⟩
                clear hJ
                sym =>
                  fsteps_nogrp
                  · -- `assign[j] == 0#8`
                    fstep
                    fsteps_nogrp
                    ftactic =>
                      have hJ1 : ∀ (fxN : BitVec 64) (aBsN : List (BitVec 8))
                          (outN : BwenCertOutStruct) (mN : Mem 64),
                          aBsN.length = assignBs.length →
                          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                              ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                              ps.pGroupW] ⋆
                            array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aBsN ⋆
                            array64 thetaPtr thetaWs ⋆
                            array64 outPtr [outN.D_lo, outN.P_hi, outN.gap_hi, outN.rad_hi,
                              outN.tmp_lo, outN.tmp_hi, outN.certified, outN.screenedCount,
                              outN.errCode] ⋆
                            Rrest) mN →
                          (∀ k : Fin P.p,
                            decodeAssign P.p aBsN k = a0 k ∨
                            (a0 k = .undec ∧ decodeAssign P.p aBsN k = .fixed0 ∧
                              f64IsFinite gapHi = true ∧ 0 ≤ f64ValRat gapHi ∧
                              ∃ cj : Rat,
                                (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                                  P.xtVec θ k * z ≤ P.penCoord k z + cj) ∧
                                cj + f64ValRat gapHi < lam0 k)) →
                          J (fxN, ()) mN := by
                        intro fxN aBsN outN mN haLN hmN hSN
                        apply hJ (fxN, ()) mN
                        sym => fsteps_nogrp; tactic => exact hJstep fxN aBsN outN mN haLN hmN hSN
                      clear hJ
                      have hstE : aBs[j.toNat]'(by omega) = aBs.getD j.toNat 0#8 :=
                        getElem_eq_getD aBs 0#8 (by omega) rfl
                      have hst0 : aBs[j.toNat]'(by omega) = 0#8 := by
                        have h032 : BitVec.setWidth 32 (aBs[j.toNat]'(by omega)) = 0#32 :=
                          by assumption
                        bv_omega
                      have hmDotJ :
                          (cell64 (outPtr + 32#64) outL.tmp_lo ⋆
                           cell64 (outPtr + 40#64) outL.tmp_hi ⋆
                           (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                            array (t := i8) assignPtr aBs ⋆ array64 thetaPtr thetaWs ⋆
                            (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                             array64 (outPtr + 48#64)
                               [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R)) mL := by
                        have h1 := (hProbEq aBs outL mL).mpr hmL
                        rw [bwenCertOutMem_split_tmp] at h1
                        exact sep_cast h1 (by ac_rfl)
                      have hColT : ∀ mR,
                          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                            array (t := i8) assignPtr aBs ⋆ array64 thetaPtr thetaWs ⋆
                            (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                             array64 (outPtr + 48#64)
                               [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R) mR →
                          (∃ Ra, (array64 (ps.pX + j * ps.n * 8#64)
                            ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) mR) ∧
                          (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := by
                        intro mR hmR
                        refine ⟨?_, ⟨ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                            array (t := i8) assignPtr aBs ⋆
                            (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                             array64 (outPtr + 48#64)
                               [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R,
                          sep_cast hmR (by ac_rfl)⟩⟩
                        unfold ProbMem at hmR
                        exact array64_col_extract hXLen hjLt hPn hPnMax hPpMax
                          (BwenProbMem probPtr ps ⋆ array64 ps.pY pb.yWs ⋆
                            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                            array64 ps.pHi pb.hiWs ⋆
                            (if ps.nGroups = 0#64 then emp
                             else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                                  array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                                  array64 ps.pGroupW pb.gWws) ⋆
                            array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aBs ⋆
                            array64 thetaPtr thetaWs ⋆
                            (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                             array64 (outPtr + 48#64)
                               [outL.certified, outL.screenedCount, outL.errCode]) ⋆ R)
                          (sep_cast hmR (by ac_rfl))
                      refine head_wp_call
                        (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                          outPtr + 32#64, outPtr + 40#64, ())) rfl
                        (hDot (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                          outPtr + 32#64, outPtr + 40#64, ()) mL _ X
                          ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
                            outL.tmp_lo, outL.tmp_hi, _, hmDotJ, hColT,
                            by rw [col_take_len hXLen hjLt, hPn],
                            by omega, by unfold bwenMaxDim at hPnMax; omega,
                            fun okDj loJ hiJ mJ hmJ hokDj => ?_⟩)
                      let outJ : BwenCertOutStruct := { outL with tmp_lo := loJ, tmp_hi := hiJ }
                      have hmJExp := (hProbEq aBs outJ mJ).mp (by
                        rw [bwenCertOutMem_split_tmp]; exact sep_cast hmJ (by ac_rfl))
                      clear hmJ
                      cases okDj
                      · sym =>
                          fsteps_nogrp
                          tactic => exact hJ1 fixed aBs outJ mJ haLen hmJExp hSound
                      obtain ⟨_, _, _, hxtLo, hxtHi⟩ := hokDj rfl
                      rw [dot_col_eq_xtVec (j := ⟨j.toNat, hjLt⟩) hPn
                        (fun i => (hXVal i ⟨j.toNat, hjLt⟩).2)] at hxtLo hxtHi
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine head_wp_call (vs := (probPtr, j, loJ, hiJ, ())) rfl
                            (hCoord (probPtr, j, loJ, hiJ, ()) mJ _ X
                              ⟨ps, pb, P,
                                array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aBs ⋆
                                  array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outJ ⋆ R,
                                sep_cast ((hProbEq aBs outJ mJ).mpr hmJExp) (by ac_rfl),
                                hVal, hjLt, fun cj hcjSpec => ?_⟩)
                          sym =>
                            fstep
                            ftactic =>
                              have hJ2 : ∀ (fxN : BitVec 64) (aBsN : List (BitVec 8))
                                  (outN : BwenCertOutStruct) (mN : Mem 64),
                                  aBsN.length = assignBs.length →
                                  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                      ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                                    array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aBsN ⋆
                                    array64 thetaPtr thetaWs ⋆
                                    array64 outPtr [outN.D_lo, outN.P_hi, outN.gap_hi, outN.rad_hi,
                                      outN.tmp_lo, outN.tmp_hi, outN.certified, outN.screenedCount,
                                      outN.errCode] ⋆
                                    Rrest) mN →
                                  (∀ k : Fin P.p,
                                    decodeAssign P.p aBsN k = a0 k ∨
                                    (a0 k = .undec ∧ decodeAssign P.p aBsN k = .fixed0 ∧
                                      f64IsFinite gapHi = true ∧ 0 ≤ f64ValRat gapHi ∧
                                      ∃ cj : Rat,
                                        (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                                          P.xtVec θ k * z ≤ P.penCoord k z + cj) ∧
                                        cj + f64ValRat gapHi < lam0 k)) →
                                  J (fxN, ()) mN := by
                                intro fxN aBsN outN mN haLN hmN hSN
                                apply hJ (fxN, ()) mN
                                sym =>
                                  fsteps_nogrp
                                  tactic => exact hJ1 fxN aBsN outN mN haLN hmN hSN
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · -- finite `cj`
                                  fcall hAddHi; rename_i sumHi hSumAdd
                                  fstep
                                  ftactic =>
                                    have hJ3 : ∀ (fxN : BitVec 64) (aBsN : List (BitVec 8))
                                        (outN : BwenCertOutStruct) (mN : Mem 64),
                                        aBsN.length = assignBs.length →
                                        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                            ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                            ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                                          array64 lam0Ptr lam0Ws ⋆
                                          array (t := i8) assignPtr aBsN ⋆
                                          array64 thetaPtr thetaWs ⋆
                                          array64 outPtr [outN.D_lo, outN.P_hi, outN.gap_hi,
                                            outN.rad_hi, outN.tmp_lo, outN.tmp_hi, outN.certified,
                                            outN.screenedCount, outN.errCode] ⋆
                                          Rrest) mN →
                                        (∀ k : Fin P.p,
                                          decodeAssign P.p aBsN k = a0 k ∨
                                          (a0 k = .undec ∧ decodeAssign P.p aBsN k = .fixed0 ∧
                                            f64IsFinite gapHi = true ∧ 0 ≤ f64ValRat gapHi ∧
                                            ∃ cj : Rat,
                                              (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                                                P.xtVec θ k * z ≤ P.penCoord k z + cj) ∧
                                              cj + f64ValRat gapHi < lam0 k)) →
                                        J (fxN, ()) mN := by
                                      intro fxN aBsN outN mN haLN hmN hSN
                                      apply hJ (fxN, ()) mN
                                      sym =>
                                        fsteps_nogrp
                                        tactic => exact hJ2 fxN aBsN outN mN haLN hmN hSN
                                    clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · -- finite `sum_hi` and `sum_hi < lam0[j]` -> fix to `1#8`!
                                        tactic =>
                                          have hcjF : f64IsFinite cj = true :=
                                            (f64IsFinite_iff_expMask _).mpr (by assumption)
                                          have hSumF : f64IsFinite sumHi = true :=
                                            (f64IsFinite_iff_expMask _).mpr (by assumption)
                                          obtain ⟨_, _, hSumLe⟩ := hSumAdd hSumF
                                          have hlamE : lam0Ws[j.toNat]'(by omega) =
                                              lam0Ws.getD j.toNat 0#64 :=
                                            getElem_eq_getD lam0Ws 0#64 (by omega) rfl
                                          have hlamF : f64IsFinite (lam0Ws[j.toNat]'(by omega)) =
                                              true := by
                                            rw [hlamE]; exact (hlamVal ⟨j.toNat, hjLt⟩).1
                                          have hlamV : f64ValRat (lam0Ws[j.toNat]'(by omega)) =
                                              lam0 ⟨j.toNat, hjLt⟩ := by
                                            rw [hlamE]; exact (hlamVal ⟨j.toNat, hjLt⟩).2
                                          have hlt : f64ValRat sumHi < lam0 ⟨j.toNat, hjLt⟩ := by
                                            rw [← hlamV]
                                            exact (fcmpLeaf_eq_rat_lt hSumF hlamF).mp
                                              (by assumption)
                                          have hcjBound : ∀ z : Rat,
                                              loSat (P.lo ⟨j.toNat, hjLt⟩) z →
                                              hiSat (P.hi ⟨j.toNat, hjLt⟩) z →
                                              P.xtVec θ ⟨j.toNat, hjLt⟩ * z ≤
                                                P.penCoord ⟨j.toNat, hjLt⟩ z + f64ValRat cj :=
                                            fun z hlo hhi =>
                                              (hcjSpec hcjF).2.2 (P.xtVec θ ⟨j.toNat, hjLt⟩) z
                                                hxtLo hxtHi hlo hhi
                                          refine hJ3 (fixed + 1#64) (aBs.set j.toNat 1#8) outJ _
                                            (by simp [haLen]) (by framecalc) fun k => ?_
                                          by_cases hkj : k.val = j.toNat
                                          · have hkeq : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                                            subst hkeq
                                            have hcurU : decodeAssign P.p aBs ⟨j.toNat, hjLt⟩ =
                                                .undec := by
                                              unfold decodeAssign decodeNodeState
                                              rw [← hstE, hst0]; rfl
                                            have hnewF0 : decodeAssign P.p (aBs.set j.toNat 1#8)
                                                ⟨j.toNat, hjLt⟩ = .fixed0 := by
                                              unfold decodeAssign decodeNodeState
                                              have hg : (aBs.set j.toNat 1#8).getD j.toNat 0#8 =
                                                  1#8 := by
                                                simp [List.getD_eq_getElem?_getD,
                                                  show j.toNat < aBs.length by omega]
                                              rw [hg]; rfl
                                            have ha0U : a0 ⟨j.toNat, hjLt⟩ = .undec := by
                                              rcases hSound ⟨j.toNat, hjLt⟩ with heq | ⟨_, hf0, _⟩
                                              · rw [← heq, hcurU]
                                              · rw [hcurU] at hf0; cases hf0
                                            exact Or.inr ⟨ha0U, hnewF0, hGapF, hGapNN, f64ValRat cj,
                                              hcjBound, by grind⟩
                                          · have hget : (aBs.set j.toNat 1#8).getD k.val 0#8 =
                                                aBs.getD k.val 0#8 := by
                                              simp [List.getD_eq_getElem?_getD,
                                                List.getElem?_set_ne (by omega : j.toNat ≠ k.val)]
                                            have heqD : decodeAssign P.p (aBs.set j.toNat 1#8) k =
                                                decodeAssign P.p aBs k := by
                                              unfold decodeAssign; rw [hget]
                                            rw [heqD]; exact hSound k
                                      · tactic => exact hJ3 fixed aBs outJ mJ haLen hmJExp hSound
                                      · tactic => exact hJ3 fixed aBs outJ mJ haLen hmJExp hSound
                                · tactic => exact hJ2 fixed aBs outJ mJ haLen hmJExp hSound
                  · -- `assign[j] != 0#8` -> skip
                    tactic => exact hJstep fixed aBs outL mL haLen hmL hSound
            · -- Exit loop (`j = p`)
              tactic =>
                exact hQ fixed aBs outL mL haLen ((hProbEq aBs outL mL).mpr hmL) hSound
    · -- `!(gap_hi >= 0.0)` -> return 0
      tactic =>
        exact hQ 0#64 assignBs out0 mem rfl ((hProbEq assignBs out0 mem).mpr hm0)
          (fun _ => Or.inl rfl)
    · -- non-finite `gap_hi` -> return 0
      tactic =>
        exact hQ 0#64 assignBs out0 mem rfl ((hProbEq assignBs out0 mem).mpr hm0)
          (fun _ => Or.inl rfl)

#assert_std3 bwen_l0_vsolv_node_dual_lower_wp
#assert_std3 bwen_l0_vsolv_screen_node_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DualAndScreen
