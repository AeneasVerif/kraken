/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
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
# `NumOpt.Proofs.L0Card.DualAndScreen`: WP Proofs for `compute_conj`, `select_mu`,
  `node_dual_lower`, & `screen_node`

Verifies the 4 dual-bound and simultaneous screening functions of `bwen_l0_card_solver.h`
(`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides):
1. `bwen_l0_card_compute_conj_wp`: certifies `ConjBounds P (decodeAssign P.p assignBs) θ cjWs'`.
2. `bwen_l0_card_select_mu_wp`: memory-safety WP proof for untrusted `O(p)` Quickselect `μ`.
3. `bwen_l0_card_node_dual_lower_wp`: certifies `L0CardNodeDualCert` (`μ`-shifted `TopSum_r` dual).
4. `bwen_l0_card_screen_node_wp`: certifies strengthened simultaneous `FIXED0` + `FIXED1` screening!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DualAndScreen

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 0. Shared Pure Helpers -/

private theorem bv8_zext32_eq_iff (b : BitVec 8) (k : Nat) (hk : k < 256) :
    b.zeroExtend 32 = BitVec.ofNat 32 k ↔ b = BitVec.ofNat 8 k := by
  constructor <;> intro h <;> bv_omega

private theorem list_set_getD_eq {α : Type} (l : List α) (d : α) (i k : Nat) (v : α)
    (hi : i < l.length) :
    (l.set i v).getD k d = if k = i then v else l.getD k d := by
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; exact hi : k < (l.set k v).length),
      List.getElem_set_self, Option.getD_some]
  · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

private theorem bwenCertOutMem_split_tmp (p : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp), array64_split_add p _ 4 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆ (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  rw [show p + 32#64 + 8#64 = p + 40#64 by bv_omega, sep_emp]
  ac_rfl

private theorem cardStateMem_split_cert (stPtr : BitVec 64) (st : BwenL0CardStateStruct) :
    BwenL0CardStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
        array64 (stPtr + 72#64)
          [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
           st.poolLen, st.minDLo, st.nodesExplored]) := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutMem
  rw [array64_split_at stPtr _ 9 (by simp)]
  have h1 : (st.cert.toWords ++ [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand,
      st.pRCand, st.pWork2n, st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK,
      st.poolM, st.poolLen, st.minDLo, st.nodesExplored]).take 9 = st.cert.toWords := by
    rw [List.take_left' (by rfl)]
  have h2 : (st.cert.toWords ++ [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand,
      st.pRCand, st.pWork2n, st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK,
      st.poolM, st.poolLen, st.minDLo, st.nodesExplored]).drop 9 =
      [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
       st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
       st.poolLen, st.minDLo, st.nodesExplored] := by
    rw [List.drop_left' (by rfl)]
  rw [h1, h2]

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

private theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]; omega

private theorem finCount_range_step {p : Nat} (f : Fin p → Bool) {j : Nat} (hj : j < p) :
    finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p => (decide (k.val < j)) && f k) +
        (if f ⟨j, hj⟩ then 1 else 0) := by
  have hdisj : ∀ k : Fin p, ((decide (k.val < j)) && f k) = true →
      ((decide (k.val = j)) && f k) = false := by
    intro k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    have hne : k.val ≠ j := by omega
    simp [hne]
  have hOr : finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p => ((decide (k.val < j)) && f k) || ((decide (k.val = j)) && f k)) :=
    finCount_congr fun k => by
      by_cases h1 : k.val < j
      · have h2 : k.val < j + 1 := by omega
        have h3 : k.val ≠ j := by omega
        simp [h1, h2, h3]
      · by_cases h2 : k.val = j
        · have h3 : k.val < j + 1 := by omega
          simp [h2]
        · have h3 : ¬(k.val < j + 1) := by omega
          simp only [h1, h2, h3, decide_false, Bool.false_and, Bool.false_or]
  have hSingle : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
      if f ⟨j, hj⟩ then 1 else 0 := by
    have hc : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
        finCount (fun k : Fin p => if k = ⟨j, hj⟩ then f ⟨j, hj⟩ else false) :=
      finCount_congr fun k => by
        by_cases hkj : k = ⟨j, hj⟩
        · subst hkj; simp
        · have hv : k.val ≠ j := fun h => hkj (Fin.ext h)
          simp [hkj, hv]
    rw [hc]
    have hu := finCount_update (fun (_ : Fin p) => false) ⟨j, hj⟩ (f ⟨j, hj⟩)
    rw [finCount_false] at hu
    simp only [Bool.false_eq_true, ↓reduceIte] at hu; omega
  rw [hOr, finCount_add_disjoint _ _ hdisj, hSingle]

private theorem finCount_range_zero {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < 0)) && f k) = 0 := by
  have hc : finCount (fun k : Fin p => (decide (k.val < 0)) && f k) =
      finCount (fun (_ : Fin p) => false) :=
    finCount_congr fun k => by simp
  rw [hc]; exact finCount_false

private theorem finCount_range_full {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < p)) && f k) = finCount f :=
  finCount_congr fun k => by simp [k.isLt]

/-! ## 1. `bwen_l0_card_compute_conj_wp` -/

private c0_subexpr! ccLoopSub from bwen_l0_card_compute_conj_body at
  [to_group 1, body 0, to_jnz 1, jnzF]

private theorem cc_loop_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    {probPtr assignPtr thetaPtr cjPtr outPtr nBV pBV : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs cjWs : List (BitVec 64)} {assignBs : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hpMax : P.p ≤ l0CardMaxP)
    (hassLen : P.p ≤ assignBs.length)
    (hthetaLen : thetaWs.length = P.n) (hcjLen : cjWs.length = P.p)
    (hThetaFin : ∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true)
    (hm0 : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
      array64 thetaPtr thetaWs ⋆ array64 cjPtr cjWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m0)
    (hQ : ∀ (ok : Bool) (cjWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      cjWs'.length = P.p →
      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 thetaPtr thetaWs ⋆ array64 cjPtr cjWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      (ok = true →
        (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
        ConjBounds P (decodeAssign P.p assignBs)
          (fun i => f64ValRat (thetaWs.getD i.val 0#64)) cjWs') →
      Q (ok, ()) m') :
    wp Γ Q X (ccLoopSub probPtr assignPtr thetaPtr cjPtr outPtr nBV pBV) m0 := by
  subst hnBV hpBV
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let assign := decodeAssign P.p assignBs
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j :=
    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold ccLoopSub
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) mL =>
      ∃ (cjCur : List (BitVec 64)) (outL : BwenCertOutStruct),
        (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
          array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ BwenCertOutMem outPtr outL ⋆ R) mL ∧
        j.toNat ≤ P.p ∧ cjCur.length = P.p ∧
        ∀ k : Fin P.p, k.val < j.toNat → assign k ≠ .fixed0 →
          f64IsFinite (cjCur.getD k.val 0#64) = true ∧
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cjCur.getD k.val 0#64))
    (fun (j, ()) _ => P.p - j.toNat)
    (fun Jt hJt => ?_) (fun Jt (j, ()) mL hinvL ihL => ?_)
  · sym =>
      fsteps
      tactic => exact ⟨cjWs, out0, hm0, Nat.zero_le _, hcjLen, fun _ h => by simp at h⟩
  · rcases hinvL with ⟨cjCur, outL, hmL, hjLe, hcjCurL, hBounds⟩
    have hmExp :
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
          array64 cjPtr cjCur ⋆
          array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
            outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
          (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
           array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
           array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
           (if ps.nGroups = 0#64 then emp
            else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                 array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                 array64 ps.pGroupW pb.gWws) ⋆ R)) mL := by
      unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
        BwenCertOutStruct.toWords at hmL
      exact sep_cast hmL (by ac_rfl)
    have hPack : ∀ (cjN : List (BitVec 64)) (outN : BwenCertOutStruct) (mN : Mem 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
          array64 cjPtr cjN ⋆
          array64 outPtr [outN.D_lo, outN.P_hi, outN.gap_hi, outN.rad_hi,
            outN.tmp_lo, outN.tmp_hi, outN.certified, outN.screenedCount, outN.errCode] ⋆
          (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
           array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
           array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
           (if ps.nGroups = 0#64 then emp
            else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                 array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                 array64 ps.pGroupW pb.gWws) ⋆ R)) mN →
        (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
          array64 thetaPtr thetaWs ⋆ array64 cjPtr cjN ⋆ BwenCertOutMem outPtr outN ⋆ R) mN := by
      intro cjN outN mN hmN
      unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
      exact sep_cast hmN (by ac_rfl)
    clear hmL
    sym =>
      fsteps_nogrp
      · -- `j < p`: step into `if (assign[j] == FIXED0)` join block `J`
        fstep
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hpMax; omega)
          have hassJ : assignBs[j.toNat]'(by omega) = assignBs.getD j.toNat 0#8 :=
            getElem_eq_getD assignBs 0#8 (by omega) rfl
          have hJnext : ∀ (cjN : List (BitVec 64)) (outN : BwenCertOutStruct) (mN : Mem 64),
              (cjN.length = P.p ∧
               (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                 array64 thetaPtr thetaWs ⋆ array64 cjPtr cjN ⋆ BwenCertOutMem outPtr outN ⋆ R) mN ∧
               ∀ k : Fin P.p, k.val < j.toNat + 1 → assign k ≠ .fixed0 →
                 f64IsFinite (cjN.getD k.val 0#64) = true ∧
                 ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                   P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cjN.getD k.val 0#64)) →
              J () mN := by
            intro cjN outN mN ⟨hcjNL, hmN, hBN⟩
            apply hJ () mN
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic => exact ⟨cjN, outN, hmN, by rw [hj1]; omega, hcjNL, by rw [hj1]; exact hBN⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `assign[j] == FIXED0`: store `cj_buf[j] = 0.0`
              tactic =>
                have hf0z : (assignBs[j.toNat]'(by omega)).zeroExtend 32 = 1#32 := by assumption
                have hf0 : assignBs[j.toNat]'(by omega) = 1#8 :=
                  (bv8_zext32_eq_iff _ 1 (by decide)).mp hf0z
                refine hJnext (cjCur.set j.toNat 0#64) outL _ ⟨by simp [hcjCurL], ?_,
                  fun k hk hne => ?_⟩
                · exact hPack _ outL _ (by framecalc)
                · rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                  by_cases hkj : k.val = j.toNat
                  · exfalso
                    have hkf : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                    subst hkf; apply hne
                    dsimp only [assign, decodeAssign]; rw [← hassJ, hf0]; rfl
                  · simp only [hkj, ↓reduceIte]; exact hBounds k (by omega) hne
            · -- `assign[j] != FIXED0`: `iv_dot_f64` + `bwen_coord_conj_hi_p`
              ftactic =>
                have hmP := hPack cjCur outL mL hmExp
                let colJ := (pb.xWs.drop (j.toNat * P.n)).take P.n
                have hColLen : colJ.length = P.n := col_take_len hXLen hjLt
                have hDotPre :
                    (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
                      (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                       array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode] ⋆
                       ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                       array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R)) mL := by
                  rw [bwenCertOutMem_split_tmp] at hmP
                  exact sep_cast hmP (by ac_rfl)
                have hDotRead : ∀ mR,
                    (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                     array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode] ⋆
                     ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                     array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R) mR →
                    (∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) colJ ⋆ Ra) mR) ∧
                    (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := by
                  intro mR hmR
                  refine ⟨?_, ⟨array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                    array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode] ⋆
                    ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                    array64 cjPtr cjCur ⋆ R, sep_cast hmR (by ac_rfl)⟩⟩
                  have hjn_le : j.toNat * P.n ≤ pb.xWs.length := by
                    rw [hXLen, Nat.mul_comm]; exact Nat.mul_le_mul_left P.n (Nat.le_of_lt hjLt)
                  have haddr : ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) = ps.pX + j * ps.n *
                    8#64 := by
                    congr 1; apply BitVec.eq_of_toNat_eq
                    unfold bwenMaxDim at hPnMax; unfold l0CardMaxP at hpMax
                    have hjn_lt : j.toNat * P.n < 2 ^ 35 := by
                      have := Nat.mul_le_mul (by omega : j.toNat ≤ 16384) hPnMax; omega
                    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hPn]
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega)]
                    omega
                  unfold ProbMem BwenProbMem at hmR
                  rw [array64_split_at ps.pX pb.xWs (j.toNat * P.n) hjn_le,
                    array64_split_at (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)))
                      (pb.xWs.drop (j.toNat * P.n)) P.n
                      (by simp [hXLen]; have :=
                        Nat.mul_le_mul_right P.n hjLt; rw [Nat.succ_mul] at this; rw [Nat.mul_comm
                        P.n P.p]; omega),
                    haddr] at hmR
                  dsimp only [colJ]
                  exact ⟨array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                    array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode] ⋆
                    array64 probPtr ps.toWords ⋆
                    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
                    array64 (ps.pX + j * ps.n * 8#64 + BitVec.ofNat 64 (8 * P.n))
                      ((pb.xWs.drop (j.toNat * P.n)).drop P.n) ⋆
                    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
                    array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    (if ps.nGroups = 0#64 then emp
                     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                          array64 ps.pGroupW pb.gWws) ⋆
                    array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                    array64 cjPtr cjCur ⋆ R, sep_cast hmR (by ac_rfl)⟩
                have hReassemble : ∀ (lo1 hi1 : BitVec 64) (m1 : Mem 64),
                    (cell64 (outPtr + 32#64) lo1 ⋆ cell64 (outPtr + 40#64) hi1 ⋆
                      (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                       array64 (outPtr + 48#64) [outL.certified, outL.screenedCount, outL.errCode] ⋆
                       ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                       array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R)) m1 →
                    (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                      array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆
                      BwenCertOutMem outPtr { outL with tmp_lo := lo1, tmp_hi := hi1 } ⋆ R) m1 := by
                  intro lo1 hi1 m1 hm1
                  rw [bwenCertOutMem_split_tmp]
                  exact sep_cast hm1 (by ac_rfl)
                clear hmExp hmP
                refine head_wp_call (vs :=
                  (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                  (hDot _ mL _ X ⟨colJ, thetaWs, outL.tmp_lo, outL.tmp_hi, _, hDotPre, hDotRead,
                    by dsimp only; rw [hPn]; exact hColLen,
                    by dsimp only; omega,
                    by dsimp only; unfold bwenMaxDim at hPnMax; omega,
                    fun okDot lo1 hi1 m1 hm1 hokDot => ?_⟩)
                have hm1P := hReassemble lo1 hi1 m1 hm1
                let out1 : BwenCertOutStruct := { outL with tmp_lo := lo1, tmp_hi := hi1 }
                cases okDot
                · have hm1E :
                      (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
                        out1.tmp_lo, out1.tmp_hi, out1.certified, out1.screenedCount,
                          out1.errCode] ⋆
                        (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                          array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R)) m1 := by
                    unfold BwenCertOutMem BwenCertOutStruct.toWords at hm1P
                    exact sep_cast hm1P (by ac_rfl)
                  clear hm1 hm1P
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine hQ false cjCur { out1 with D_lo := ivNInfBits, errCode :=
                        bwenErrDualInfeas } _ hcjCurL ?_ (fun h => nomatch h)
                      unfold BwenCertOutMem BwenCertOutStruct.toWords
                      dsimp only [ivNInfBits, bwenErrDualInfeas]
                      framecalc
                · obtain ⟨hlo1F, hhi1F, _, hDotLo, hDotHi⟩ := hokDot rfl
                  have hDotEq := dot_col_eq_xtVec (thetaWs := thetaWs) (j :=
                    ⟨j.toNat, hjLt⟩) hPn (fun i => (hXVal i ⟨j.toNat, hjLt⟩).2)
                  rw [hDotEq] at hDotLo hDotHi
                  have hm1E :
                      (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
                        out1.tmp_lo, out1.tmp_hi, out1.certified, out1.screenedCount,
                          out1.errCode] ⋆
                        (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                          array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R)) m1 := by
                    unfold BwenCertOutMem BwenCertOutStruct.toWords at hm1P
                    exact sep_cast hm1P (by ac_rfl)
                  clear hm1 hm1P
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hm1C : (ProbMem probPtr ps pb ⋆
                          (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
                            out1.tmp_lo, out1.tmp_hi, out1.certified, out1.screenedCount,
                              out1.errCode] ⋆
                           array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                           array64 cjPtr cjCur ⋆ R)) m1 := sep_cast hm1E (by ac_rfl)
                      refine head_wp_call (vs := (probPtr, j, lo1, hi1, ())) rfl
                        (hCoord _ m1 _ X ⟨ps, pb, P, _, hm1C, hVal, hjLt,
                          fun cjBit hcjSpec => ?_⟩)
                      clear hm1C
                      sym =>
                        fsteps_nogrp
                        · -- finite `cjBit` -> store `cj_buf[j] = cjBit`!
                          tactic =>
                            have hcjF : f64IsFinite cjBit = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            obtain ⟨_, _, hFen⟩ := hcjSpec hcjF
                            refine hJnext (cjCur.set j.toNat cjBit) out1 _ ⟨by simp [hcjCurL], ?_,
                              fun k hk hne => ?_⟩
                            · unfold BwenCertOutMem BwenCertOutStruct.toWords
                              framecalc
                            · rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                              by_cases hkj : k.val = j.toNat
                              · have hkf : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                                subst hkf; simp only [↓reduceIte]
                                refine ⟨hcjF, fun z hlo hhi => ?_⟩
                                exact hFen (P.xtVec θ ⟨j.toNat, hjLt⟩) z hDotLo hDotHi hlo hhi
                              · simp only [hkj, ↓reduceIte]; exact hBounds k (by omega) hne
                        · -- non-finite `cjBit` -> return false!
                          tactic =>
                            refine hQ false cjCur { out1 with D_lo := ivNInfBits, errCode :=
                              bwenErrDualInfeas } _ hcjCurL ?_ (fun h => nomatch h)
                            unfold BwenCertOutMem BwenCertOutStruct.toWords
                            dsimp only [ivNInfBits, bwenErrDualInfeas]
                            framecalc
      · -- exit loop (`j = p`): return true!
        tactic =>
          have hjEq : j.toNat = P.p := by omega
          refine hQ true cjCur outL mL hcjCurL (hPack cjCur outL mL hmExp) fun _ =>
            ⟨hThetaFin, fun k hne => hBounds k (by omega) hne⟩

public theorem bwen_l0_card_compute_conj_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec) :
    ∀ xs m Q X, bwenL0CardComputeConjSpec xs m Q X →
      Func.wp Γ bwen_l0_card_compute_conj_body xs m Q X := by
  rintro ⟨probPtr, assignPtr, thetaPtr, cjPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, cjWs, assignBs, out0, R, hm, hVal, hpMax, hassLen, _hassLt,
      hthetaLen, hcjLen, hQ⟩
  unfold Func.wp bwen_l0_card_compute_conj_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hmExp :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 thetaPtr thetaWs ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
          out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
        (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
         array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
         array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
         (if ps.nGroups = 0#64 then emp
          else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
               array (t := i32) ps.pGroupKind pb.gKindWs ⋆
               array64 ps.pGroupW pb.gWws) ⋆
         array (t := i8) assignPtr assignBs ⋆ array64 cjPtr cjWs ⋆ R)) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (i, ()) => i.toNat ≤ P.n ∧
          ∀ k : Fin P.n, k.val < i.toNat → f64IsFinite (thetaWs.getD k.val 0#64) = true)
        (fun (i, ()) => P.n - i.toNat)
        (fun Jt hJt => ?_) (fun Jt (i, ()) hinvT ihT => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
      · rcases hinvT with ⟨hiLe, hok⟩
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
              · have hE : thetaWs[i.toNat]'(by omega) = thetaWs.getD k.val 0#64 :=
                  getElem_eq_getD thetaWs 0#64 (by omega) hki.symm
                rw [← hE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
              · exact hok k (by omega)
          · tactic =>
              refine hQ false cjWs { out0 with D_lo := ivNInfBits, errCode :=
                bwenErrDualNonfin } _ hcjLen ?_ (fun h => nomatch h)
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
                BwenCertOutStruct.toWords
              dsimp only [ivNInfBits, bwenErrDualNonfin]
              framecalc
          · tactic =>
              have hmPack : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                  array64 thetaPtr thetaWs ⋆ array64 cjPtr cjWs ⋆ BwenCertOutMem outPtr out0 ⋆
                    R) mem := by
                unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
                  BwenCertOutStruct.toWords
                exact sep_cast hmExp (by ac_rfl)
              exact cc_loop_wp Γ hDot hCoord rfl rfl hVal hpMax hassLen hthetaLen hcjLen
                (fun k => hok k (by omega)) hmPack hQ

/-! ## 2. `bwen_l0_card_select_mu_wp` (Pure Memory Safety) -/

private c0_subexpr! smQselSub from bwen_l0_card_select_mu_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF]

private theorem select_mu_qsel_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {lam0Ptr assignPtr cjPtr gPtr pBV rBV cntBV : BitVec 64}
    {lam0Ws cjWs gCur : List (BitVec 64)} {assignBs : List (BitVec 8)}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (_hpM : pBV.toNat ≤ l0CardMaxP)
    (hgL : gCur.length = pBV.toNat)
    (hcntLe : cntBV.toNat ≤ pBV.toNat)
    (hrLt : rBV.toNat < cntBV.toNat)
    (hm0 : (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
      array64 cjPtr cjWs ⋆ array64 gPtr gCur ⋆ R) m0)
    (hQ : ∀ (muBit : BitVec 64) (gWs' : List (BitVec 64)) (m' : Mem 64),
      gWs'.length = pBV.toNat →
      (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 cjPtr cjWs ⋆ array64 gPtr gWs' ⋆ R) m' →
      Q (muBit, ()) m') :
    wp Γ Q X (smQselSub gPtr rBV cntBV) m0 := by
  let p := pBV.toNat
  unfold smQselSub
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (loBV, hiBV, iterBV, ()) mL =>
      ∃ gW : List (BitVec 64),
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
          array64 cjPtr cjWs ⋆ array64 gPtr gW ⋆ R) mL ∧
        gW.length = p ∧ loBV.toNat ≤ rBV.toNat ∧ rBV.toNat < hiBV.toNat ∧
        hiBV.toNat ≤ cntBV.toNat ∧ iterBV.toNat ≤ cntBV.toNat)
    (fun (_, _, iterBV, ()) _ => cntBV.toNat - iterBV.toNat)
    (fun Jt hJt => ?_) (fun Jt (loBV, hiBV, iterBV, ()) mL hinvL ihL => ?_)
  · sym => fsteps; tactic => exact ⟨gCur, hm0, hgL, by simp, hrLt, Nat.le_refl _, Nat.zero_le _⟩
  · rcases hinvL with ⟨gW, hmL, hgWL, hloLeR, hrLtHi, hhiLeCnt, hiterLe⟩
    sym =>
      fstep
      ftactic =>
        have hExit : ∀ (mE : Mem 64),
            (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
              array64 cjPtr cjWs ⋆ array64 gPtr gW ⋆ R) mE →
            J () mE := by
          intro mE hmE
          apply hJ () mE
          sym =>
            fsteps_nogrp
            · tactic => exact hQ _ gW mE hgWL hmE
            · tactic => exact hQ 0#64 gW mE hgWL hmE
            · tactic => exact hQ 0#64 gW mE hgWL hmE
        clear hJ
        sym =>
          fsteps_nogrp
          · -- `lo + 1 < hi && iter < cnt`: already stepped swaps, now at partition loop!
            ftactic =>
              have hiterLt : iterBV.toNat < cntBV.toNat := by assumption
              refine wp_loop_inv (ts := [i64, i64])
                (fun (storeBV, kBV, ()) mP =>
                  ∃ gP : List (BitVec 64),
                    (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                      array64 cjPtr cjWs ⋆ array64 gPtr gP ⋆ R) mP ∧
                    gP.length = p ∧ loBV.toNat ≤ storeBV.toNat ∧
                    storeBV.toNat ≤ kBV.toNat ∧ kBV.toNat < hiBV.toNat)
                (fun (_, kBV, ()) _ => hiBV.toNat - kBV.toNat)
                (fun Jp hJp => ?_) (fun Jp (storeBV, kBV, ()) mP hinvP ihP => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    exact ⟨_, by framecalc, by omega, Nat.le_refl _, Nat.le_refl _, by omega⟩
              · rcases hinvP with ⟨gP, hmP, hgPL, hloLeS, hsLeK, hkLtHi⟩
                sym =>
                  fsteps_nogrp
                  · -- `k + 1 < hi`: step into `if (g_buf[k] > piv)` join `J (storeNext)`
                    fstep
                    ftactic =>
                      have hk1 : (kBV + 1).toNat = kBV.toNat + 1 :=
                        bv64_add1_toNat kBV (by have := pBV.isLt; omega)
                      have hk1Lt : kBV.toNat + 1 < hiBV.toNat := by omega
                      have hs1 : (storeBV + 1).toNat = storeBV.toNat + 1 :=
                        bv64_add1_toNat storeBV (by have := pBV.isLt; omega)
                      have hPartStep : ∀ (sN : BitVec 64) (mN : Mem 64),
                          (∃ gN : List (BitVec 64),
                            (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                              array64 cjPtr cjWs ⋆ array64 gPtr gN ⋆ R) mN ∧
                            gN.length = p ∧ loBV.toNat ≤ sN.toNat ∧ sN.toNat ≤ kBV.toNat + 1) →
                          J (sN, ()) mN := by
                        intro sN mN ⟨gN, hmN, hgNL, h1, h2⟩
                        apply hJ (sN, ()) mN
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [hk1]; omega
                          · tactic => exact ⟨gN, hmN, hgNL, h1, by rw [hk1]; exact h2,
                            by rw [hk1]; omega⟩
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            exact ⟨_, by framecalc, by omega, by rw [hs1]; omega,
                              by rw [hs1]; omega⟩
                        · tactic => exact ⟨gP, hmP, hgPL, hloLeS, by omega⟩
                  · -- exit partition loop: swap `g[hi-1]` and `g[store]`, then `if (store == r)` jo
                    fsteps_nogrp
                    fstep
                    ftactic =>
                      have hit1 : (iterBV + 1).toNat = iterBV.toNat + 1 :=
                        bv64_add1_toNat iterBV (by have := pBV.isLt; omega)
                      have hs1 : (storeBV + 1).toNat = storeBV.toNat + 1 :=
                        bv64_add1_toNat storeBV (by have := pBV.isLt; omega)
                      have hRangeStep : ∀ (loN hiN : BitVec 64) (mN : Mem 64),
                          (∃ gN : List (BitVec 64),
                            (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                              array64 cjPtr cjWs ⋆ array64 gPtr gN ⋆ R) mN ∧
                            gN.length = p ∧ loN.toNat ≤ rBV.toNat ∧ rBV.toNat < hiN.toNat ∧
                            hiN.toNat ≤ cntBV.toNat) →
                          J (loN, hiN, ()) mN := by
                        intro loN hiN mN ⟨gN, hmN, hgNL, h1, h2, h3⟩
                        apply hJ (loN, hiN, ()) mN
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [hit1]; omega
                          · tactic => exact ⟨gN, hmN, hgNL, h1, h2, h3, by rw [hit1]; omega⟩
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have heqR : storeBV = rBV := by assumption
                            rw [heqR]
                            have hr1 := bv64_add1_toNat rBV (by have := pBV.isLt; omega)
                            exact ⟨_, by framecalc, by omega, Nat.le_refl _, by rw [hr1]; omega,
                              by rw [hr1]; omega⟩
                        · -- `store != r`: inner `if (store < r)` group
                          fstep
                          ftactic =>
                            have hRangeStep2 : ∀ (loN hiN : BitVec 64) (mN : Mem 64),
                                (∃ gN : List (BitVec 64),
                                  (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                                    array64 cjPtr cjWs ⋆ array64 gPtr gN ⋆ R) mN ∧
                                  gN.length = p ∧ loN.toNat ≤ rBV.toNat ∧ rBV.toNat < hiN.toNat ∧
                                  hiN.toNat ≤ cntBV.toNat) →
                                J (loN, hiN, ()) mN := fun loN hiN mN hP =>
                              hJ (loN, hiN, ()) mN (by sym => fsteps_nogrp; tactic => exact hP)
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hsLtR : storeBV.toNat < rBV.toNat := by assumption
                                  exact ⟨_, by framecalc, by omega, by rw [hs1]; omega, hrLtHi,
                                    hhiLeCnt⟩
                              · tactic =>
                                  have hsGtR : rBV.toNat < storeBV.toNat := by
                                    have hne : storeBV ≠ rBV := by assumption
                                    have hnotLt : ¬(storeBV.toNat < rBV.toNat) := by assumption
                                    have : storeBV.toNat ≠ rBV.toNat :=
                                      fun h => hne (BitVec.eq_of_toNat_eq h)
                                    omega
                                  exact ⟨_, by framecalc, by omega, hloLeR, hsGtR, by omega⟩
          · tactic => exact hmL
          · tactic => exact hmL

public theorem bwen_l0_card_select_mu_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardSelectMuSpec xs m Q X →
      Func.wp Γ bwen_l0_card_select_mu_body xs m Q X := by
  rintro ⟨lam0Ptr, assignPtr, cjPtr, gPtr, pBV, rBV, ⟨⟩⟩ mem Q X
    ⟨lam0Ws, cjWs, gWs, assignBs, R, hm, hp1, hpM, hlamL, hassLe, _hassLt, hcjL, hgL, hQ⟩
  unfold Func.wp bwen_l0_card_select_mu_body
  let p := pBV.toNat
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (cntBV, jBV, ()) mL =>
          ∃ gCur : List (BitVec 64),
            (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
              array64 cjPtr cjWs ⋆ array64 gPtr gCur ⋆ R) mL ∧
            gCur.length = p ∧ cntBV.toNat ≤ jBV.toNat ∧ jBV.toNat ≤ p)
        (fun (_, jBV, ()) _ => p - jBV.toNat)
        (fun Jt hJt => ?_) (fun Jt (cntBV, jBV, ()) mL hinvL ihL => ?_)
      · sym => fsteps; tactic => exact ⟨gWs, hm, hgL, Nat.le_refl _, Nat.zero_le _⟩
      · rcases hinvL with ⟨gCur, hmL, hgCurL, hcntLeJ, hjLe⟩
        sym =>
          fsteps_nogrp
          · -- `j < p`: step into `if (assign[j] == UNDEC)` join `J (cntNext)`
            fstep
            ftactic =>
              have hjLt : jBV.toNat < p := by omega
              have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hpM; omega)
              have hc1 := bv64_add1_toNat cntBV (by unfold l0CardMaxP at hpM; omega)
              have hStepCnt : ∀ (cN : BitVec 64) (mN : Mem 64),
                  (∃ gN : List (BitVec 64),
                    (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                      array64 cjPtr cjWs ⋆ array64 gPtr gN ⋆ R) mN ∧
                    gN.length = p ∧ cN.toNat ≤ jBV.toNat + 1) →
                  J (cN, ()) mN := by
                intro cN mN ⟨gN, hmN, hgNL, hcLe⟩
                apply hJ (cN, ()) mN
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hj1]; omega
                  · tactic => exact ⟨gN, hmN, hgNL, by rw [hj1]; exact hcLe, by rw [hj1]; omega⟩
              clear hJ
              sym =>
                fsteps_nogrp
                · -- `assign[j] == 0u`: inner `if (iv_is_finite(g) && g > 0.0)` group
                  fstep
                  ftactic =>
                    have hStepInner : ∀ (cN : BitVec 64) (mN : Mem 64),
                        (∃ gN : List (BitVec 64),
                          (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
                            array64 cjPtr cjWs ⋆ array64 gPtr gN ⋆ R) mN ∧
                          gN.length = p ∧ cN.toNat ≤ jBV.toNat + 1) →
                        J (cN, ()) mN := fun cN mN hP =>
                      hJ (cN, ()) mN (by sym => fsteps_nogrp; tactic => exact hP)
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact ⟨_, by framecalc, by omega, by rw [hc1]; omega⟩
                      · tactic => exact ⟨gCur, hmL, hgCurL, by omega⟩
                      · tactic => exact ⟨gCur, hmL, hgCurL, by omega⟩
                · tactic => exact ⟨gCur, hmL, hgCurL, by omega⟩
          · -- exit collect loop (`j = p`, `cnt <= r`): return 0.0
            tactic => exact hQ 0#64 gCur mL hgCurL hmL
          · -- exit collect loop (`j = p`, `cnt > r`): quickselect!
            tactic =>
              have hrLt : rBV.toNat < cntBV.toNat := by
                have hnotLe : ¬(cntBV.toNat ≤ rBV.toNat) := by assumption
                omega
              exact select_mu_qsel_wp hpM hgCurL (by dsimp only; omega) hrLt hmL hQ

/-! ## 3. `bwen_l0_card_node_dual_lower_wp` -/

private c0_subexpr! cardNdlLoopSub from bwen_l0_card_node_dual_lower_body at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_call "iv_dot_f64", callSkip 1,
   to_jnz 1, jnzT, to_call "iv_norm2_sq_f64", callSkip 1, to_jnz 1, jnzT,
   to_call "f64_mul_hi", callSkip 1, to_call "f64_sub_lo", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! cardNdlExitSub from cardNdlLoopSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF]

private theorem card_ndl_exit_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {probPtr lam0Ptr stPtr kBV muBit dualFitLo flBV cjBV k1BV : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws thetaWs cjWs : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {cert2 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mL : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hL0Val : L0CardValidProb P lam0)
    (hkLe : kBV.toNat ≤ P.p) (hk1LeK : k1BV.toNat ≤ kBV.toNat)
    (hk1EqFull : k1BV.toNat = nodeFixed1Count (decodeAssign P.p curBs))
    (hConj : ConjBounds P (decodeAssign P.p curBs)
      (fun i => f64ValRat (thetaWs.getD i.val 0#64)) cjWs)
    (hMuF : f64IsFinite muBit = true) (hMuNN : 0 ≤ f64ValRat muBit)
    (hDualFitLe : f64ValRat dualFitLo ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)))
    (hFlLe : f64ValRat flBV ≤
      rangeSum 0 P.p (fun k : Fin P.p => if decodeAssign P.p curBs k = .fixed1 then lam0 k else 0))
    (hCjGe : rangeSum 0 P.p (fun k : Fin P.p =>
      match decodeAssign P.p curBs k with
      | .fixed0 => 0
      | .fixed1 => f64ValRat (cjWs.getD k.val 0#64)
      | .undec => max 0 (f64ValRat (cjWs.getD k.val 0#64) - lam0 k - f64ValRat muBit)) ≤
      f64ValRat cjBV)
    (hmL : (array64 stPtr [cert2.D_lo, cert2.P_hi, cert2.gap_hi, cert2.rad_hi,
        cert2.tmp_lo, cert2.tmp_hi, cert2.certified, cert2.screenedCount, cert2.errCode,
        st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
        st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
        st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
      array64 lam0Ptr lam0Ws ⋆ array64 st0.pCjBuf cjWs ⋆
      array (t := i8) st0.pCurAssign curBs ⋆
      (ProbMem probPtr ps pb ⋆ array64 st0.pThetaCand thetaWs ⋆ R)) mL)
    (hRetErr : ∀ (e d : BitVec 64) (mE : Mem 64),
      (array64 stPtr [d, cert2.P_hi, cert2.gap_hi, cert2.rad_hi,
          cert2.tmp_lo, cert2.tmp_hi, cert2.certified, cert2.screenedCount, e,
          st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
          st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
          st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        array64 lam0Ptr lam0Ws ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆
        (ProbMem probPtr ps pb ⋆ array64 st0.pThetaCand thetaWs ⋆ R)) mE →
      Q (false, ()) mE)
    (hQ : ∀ (ok : Bool) (cert' : BwenCertOutStruct) (m' : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr { st0 with cert := cert' } ⋆
        array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
      (ok = true →
        f64IsFinite cert'.D_lo = true ∧
        f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
        L0CardNodeDualCert P lam0 (decodeAssign P.p curBs) kBV.toNat
          (fun i => f64ValRat (thetaWs.getD i.val 0#64))
          (f64ValRat muBit) (f64ValRat cert'.D_lo)
          (fun j => f64ValRat (cjWs.getD j.val 0#64))) →
      Q (ok, ()) m') :
    wp Γ Q X (cardNdlExitSub stPtr kBV muBit dualFitLo flBV cjBV k1BV) mL := by
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let assign := decodeAssign P.p curBs
  let μ : Rat := f64ValRat muBit
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  unfold cardNdlExitSub
  sym =>
    fsteps_nogrp
    fcall hMulHi; rename_i rMuHi hMul
    fsteps_nogrp
    · -- finite `rMuHi`
      ftactic =>
        have hrMuF : f64IsFinite rMuHi = true :=
          (f64IsFinite_iff_expMask _).mpr (by assumption)
        sym =>
          fcall hAddHi; rename_i subHi hAddSub
          fcall hAddLo; rename_i baseLo hAddBase
          fcall hSubLo; rename_i dLoBit hSubD
          fsteps_nogrp
          · -- finite `D_lo` -> certified!
            tactic =>
              have hrLt53 : kBV.toNat - k1BV.toNat < 2 ^ 53 := by
                unfold l0CardMaxP at hPpMax; omega
              have hrExact := uitofp64_exact_lt_2_53 (kBV.toNat - k1BV.toNat) hrLt53
              have hdLoF : f64IsFinite dLoBit = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              obtain ⟨hBaseF, hSubF, hSubDLe⟩ := hSubD hdLoF
              obtain ⟨_, _, hBaseLe⟩ := hAddBase hBaseF
              obtain ⟨_, _, hSubGe⟩ := hAddSub hSubF
              obtain ⟨_, _, hMulGe⟩ := hMul hrMuF
              have hrEq : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64
                  (kBV.toNat - k1BV.toNat : Nat))) = ((kBV.toNat - nodeFixed1Count assign : Nat) :
                    Rat) := by
                rw [← hk1EqFull]; exact hrExact.2
              rw [hrEq] at hMulGe
              have hFlFull : finSum (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) =
                  rangeSum 0 P.p (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) := by
                unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
              have hCjFull : finSum (fun k : Fin P.p =>
                  match assign k with | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0
                    k - μ)) =
                  rangeSum 0 P.p (fun k : Fin P.p =>
                    match assign k with | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k -
                      lam0 k - μ)) := by
                unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
              have hDLe : f64ValRat dLoBit ≤ dot P.y θ - (1 / 2) * normSq θ -
                  ((kBV.toNat - nodeFixed1Count assign : Nat) : Rat) * μ +
                  finSum (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) -
                  finSum (fun k : Fin P.p => match assign k with
                    | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k - μ)) := by
                rw [hFlFull, hCjFull]
                dsimp only [θ, μ] at hDualFitLe hMulGe ⊢
                generalize dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
                    (1 / 2 : Rat) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64))
                      = fitR at hDualFitLe ⊢
                generalize rangeSum 0 P.p (fun k : Fin P.p => if assign k = .fixed1 then lam0 k
                  else 0) = flR at hFlLe ⊢
                generalize rangeSum 0 P.p (fun k : Fin P.p => match assign k with
                    | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k - f64ValRat
                      muBit)) = cjR at hCjGe ⊢
                generalize ((kBV.toNat - nodeFixed1Count assign : Nat) : Rat) * f64ValRat muBit =
                  rmuR at hMulGe ⊢
                grind
              refine hQ true { cert2 with D_lo := dLoBit } _ ?_ fun _ =>
                ⟨hdLoF, hMuF, hMuNN, fun k hk => (hConj k hk).2, hMuNN,
                  by rw [← hk1EqFull]; exact hk1LeK, hDLe⟩
              unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
              simp only [List.cons_append, List.nil_append]
              framecalc
          · -- non-finite `D_lo`
            tactic =>
              exact hRetErr bwenErrDualNonfin ivNInfBits _
                (by dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc)
    · -- non-finite `rMuHi`
      tactic =>
        exact hRetErr bwenErrDualNonfin ivNInfBits _
          (by dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc)

set_option maxHeartbeats 400000 in
private theorem card_ndl_loop_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {probPtr lam0Ptr stPtr kBV muBit pBV dualFitLo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws thetaWs cjWs : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {cert2 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hpBV : pBV = ps.p)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hcjLen : cjWs.length = P.p)
    (hcurLen : P.p ≤ curBs.length) (hkLe : kBV.toNat ≤ P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (_hThetaFin : ∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true)
    (hConj : ConjBounds P (decodeAssign P.p curBs)
      (fun i => f64ValRat (thetaWs.getD i.val 0#64)) cjWs)
    (hMuF : f64IsFinite muBit = true) (hMuNN : 0 ≤ f64ValRat muBit)
    (_hDualFitF : f64IsFinite dualFitLo = true)
    (hDualFitLe : f64ValRat dualFitLo ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)))
    (hm2 : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      BwenL0CardStateMem stPtr { st0 with cert := cert2 } ⋆
      array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
      array (t := i8) st0.pCurAssign curBs ⋆ R) m2)
    (hQ : ∀ (ok : Bool) (cert' : BwenCertOutStruct) (m' : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr { st0 with cert := cert' } ⋆
        array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
      (ok = true →
        f64IsFinite cert'.D_lo = true ∧
        f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
        L0CardNodeDualCert P lam0 (decodeAssign P.p curBs) kBV.toNat
          (fun i => f64ValRat (thetaWs.getD i.val 0#64))
          (f64ValRat muBit) (f64ValRat cert'.D_lo)
          (fun j => f64ValRat (cjWs.getD j.val 0#64))) →
      Q (ok, ()) m') :
    wp Γ Q X (cardNdlLoopSub lam0Ptr stPtr kBV muBit pBV dualFitLo) m2 := by
  subst hpBV
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let assign := decodeAssign P.p curBs
  let μ : Rat := f64ValRat muBit
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hm2Exp :
      (array64 stPtr [cert2.D_lo, cert2.P_hi, cert2.gap_hi, cert2.rad_hi,
          cert2.tmp_lo, cert2.tmp_hi, cert2.certified, cert2.screenedCount, cert2.errCode,
          st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
          st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
          st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        array64 lam0Ptr lam0Ws ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆
        (ProbMem probPtr ps pb ⋆ array64 st0.pThetaCand thetaWs ⋆ R)) m2 := by
    unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hm2
    simp only [List.cons_append, List.nil_append] at hm2
    exact sep_cast hm2 (by ac_rfl)
  have hRetErr : ∀ (e d : BitVec 64) (mE : Mem 64),
      (array64 stPtr [d, cert2.P_hi, cert2.gap_hi, cert2.rad_hi,
          cert2.tmp_lo, cert2.tmp_hi, cert2.certified, cert2.screenedCount, e,
          st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
          st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
          st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        array64 lam0Ptr lam0Ws ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆
        (ProbMem probPtr ps pb ⋆ array64 st0.pThetaCand thetaWs ⋆ R)) mE →
      Q (false, ()) mE := by
    intro e d mE hmE
    refine hQ false { cert2 with D_lo := d, errCode := e } mE ?_ (fun h => nomatch h)
    unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
    simp only [List.cons_append, List.nil_append]
    exact sep_cast hmE (by ac_rfl)
  clear hm2
  unfold cardNdlLoopSub
  refine wp_loop_inv_same (ts := [f64, f64, i64, i64])
    (fun (flLo, cjHi, k1BV, j, ()) =>
      j.toNat ≤ P.p ∧ f64IsFinite flLo = true ∧ f64IsFinite cjHi = true ∧
      k1BV.toNat = finCount (fun k : Fin P.p => (decide (k.val < j.toNat)) && (assign k ==
        .fixed1)) ∧
      k1BV.toNat ≤ j.toNat ∧
      f64ValRat flLo ≤
        rangeSum 0 j.toNat (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) ∧
      rangeSum 0 j.toNat (fun k : Fin P.p =>
        match assign k with
        | .fixed0 => 0
        | .fixed1 => C k
        | .undec => max 0 (C k - lam0 k - μ)) ≤ f64ValRat cjHi)
    (fun (_, _, _, j, ()) => P.p - j.toNat)
    (fun Jt hJt => ?_) (fun Jt (flLo, cjHi, k1BV, j, ()) hinvL ihL => ?_)
  · sym =>
      fsteps
      tactic =>
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero,
          (finCount_range_zero _).symm, Nat.le_refl _, ?_, ?_⟩
        · rw [hz0]; unfold rangeSum
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
          exact Rat.le_refl
        · rw [hz0]; unfold rangeSum
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
          exact Rat.le_refl
  · rcases hinvL with ⟨hjLe, hFlF, hCjF, hk1Eq, hk1Le, hFlLe, hCjGe⟩
    sym =>
      fsteps_nogrp
      · -- `j < p`: step into `if (s == FIXED1) ... else if (s != FIXED0) ...` join block `J`
        fstep
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
          have hk1_1 := bv64_add1_toNat k1BV (by unfold l0CardMaxP at hPpMax; omega)
          have hCurJ : curBs[j.toNat]'(by omega) = curBs.getD j.toNat 0#8 :=
            getElem_eq_getD curBs 0#8 (by omega) rfl
          have hCjJ : cjWs[j.toNat]'(by omega) = cjWs.getD j.toNat 0#64 :=
            getElem_eq_getD cjWs 0#64 (by omega) rfl
          have hLamJ : lam0Ws[j.toNat]'(by omega) = lam0Ws.getD j.toNat 0#64 :=
            getElem_eq_getD lam0Ws 0#64 (by omega) rfl
          have hJstep : ∀ (flN cjN k1N : BitVec 64),
              (k1N.toNat = finCount (fun k : Fin P.p =>
                  (decide (k.val < j.toNat + 1)) && (assign k == .fixed1)) ∧
               k1N.toNat ≤ j.toNat + 1 ∧
               (f64IsFinite flN = true →
                 f64ValRat flN ≤ rangeSum 0 (j.toNat + 1)
                   (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0)) ∧
               (f64IsFinite cjN = true →
                 rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                   match assign k with
                   | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k - μ)) ≤
                   f64ValRat cjN)) →
              J (flN, cjN, k1N, ()) m2 := by
            intro flN cjN k1N ⟨hk1N, hk1Nle, hFlN, hCjN⟩
            apply hJ (flN, cjN, k1N, ()) m2
            sym =>
              fstep
              ftactic =>
                have hErrJ : J () m2 := by
                  apply hJ () m2
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      exact hRetErr bwenErrDualNonfin ivNInfBits _
                        (by dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc)
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hj1]; omega
                  · tactic =>
                      have hfn : f64IsFinite flN = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have hcn : f64IsFinite cjN = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      rw [hj1]; exact ⟨by omega, hfn, hcn, hk1N, hk1Nle, hFlN hfn, hCjN hcn⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · -- Branch 1a: `s == FIXED1` (2u) & `cj` finite
              fcall hAddLo; rename_i flN hAddL
              fcall hAddHi; rename_i cjN hAddH
              fsteps_nogrp
              tactic =>
                have hf1z : (curBs[j.toNat]'(by omega)).zeroExtend 32 = 2#32 := by assumption
                have hf1 : curBs[j.toNat]'(by omega) = 2#8 :=
                  (bv8_zext32_eq_iff _ 2 (by decide)).mp hf1z
                have hassF1 : assign ⟨j.toNat, hjLt⟩ = .fixed1 := by
                  dsimp only [assign, decodeAssign]; rw [← hCurJ, hf1]; rfl
                refine ⟨?_, by rw [hk1_1]; omega, fun hflNF => ?_, fun hcjNF => ?_⟩
                · rw [hk1_1, hk1Eq, finCount_range_step _ hjLt, hassF1]; rfl
                · obtain ⟨_, _, hle⟩ := hAddL hflNF
                  rw [rangeSum_step (Nat.zero_le _) hjLt, hassF1]
                  simp only [↓reduceIte]
                  have hlV : f64ValRat (lam0Ws[j.toNat]'(by omega)) = lam0 ⟨j.toNat, hjLt⟩ := by
                    rw [hLamJ]; exact (hlamVal ⟨j.toNat, hjLt⟩).2
                  grind
                · obtain ⟨_, _, hle⟩ := hAddH hcjNF
                  rw [rangeSum_step (Nat.zero_le _) hjLt, hassF1]
                  have hcV : f64ValRat (cjWs[j.toNat]'(by omega)) = C ⟨j.toNat, hjLt⟩ := by
                    dsimp only [C]; rw [hCjJ]
                  grind
            · -- Branch 1b: `s == FIXED1` (2u) & `cj` non-finite
              tactic =>
                exact hRetErr bwenErrDualNonfin ivNInfBits _
                  (by dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc)
            · -- Branch 2: `s != FIXED1`: inner `if (s != FIXED0)` group
              fstep
              ftactic =>
                have hne2z : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 2#32 := by assumption
                have hne2 : curBs[j.toNat]'(by omega) ≠ 2#8 := fun h =>
                  hne2z ((bv8_zext32_eq_iff _ 2 (by decide)).mpr h)
                have hJ2 : ∀ cjN : BitVec 64,
                    (f64IsFinite cjN = true →
                      rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                        match assign k with
                        | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k - μ)) ≤
                        f64ValRat cjN) →
                    J (cjN, ()) m2 := by
                  intro cjN hCjN
                  apply hJ (cjN, ()) m2
                  have hneF1 : assign ⟨j.toNat, hjLt⟩ ≠ .fixed1 := by
                    dsimp only [assign, decodeAssign]; rw [← hCurJ]
                    unfold decodeNodeState; by_cases h1 : curBs[j.toNat]'(by omega) = 1#8 <;> simp
                      [h1, hne2]
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine ⟨?_, by omega, fun _ => ?_, hCjN⟩
                      · rw [hk1Eq, finCount_range_step _ hjLt]
                        cases hs : assign ⟨j.toNat, hjLt⟩ <;> simp_all
                      · rw [rangeSum_step (Nat.zero_le _) hjLt]; simp [hneF1]; grind
                clear hJ
                sym =>
                  fsteps_nogrp
                  · -- `s != FIXED0` (`UNDEC`)
                    fcall hAddLo; rename_i shiftLo hShiftAdd
                    fstep
                    ftactic =>
                      have hne1z : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 1#32 := by assumption
                      have hne1 : curBs[j.toNat]'(by omega) ≠ 1#8 := fun h =>
                        hne1z ((bv8_zext32_eq_iff _ 1 (by decide)).mpr h)
                      have hassU : assign ⟨j.toNat, hjLt⟩ = .undec := by
                        dsimp only [assign, decodeAssign]; rw [← hCurJ]
                        unfold decodeNodeState; simp [hne1, hne2]
                      have hErrU : J () m2 := by
                        apply hJ () m2
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            exact hRetErr bwenErrDualNonfin ivNInfBits _
                              (by dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc)
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        -- finite `cj` and `shiftLo`
                        fcall hSubHi; rename_i diffHi hDiffSub
                        fsteps_nogrp
                        · -- `diffHi` finite: `if (diff_hi > 0.0)` group
                          fstep
                          ftactic =>
                            have hJ3 : ∀ cjN : BitVec 64,
                                (f64IsFinite cjN = true →
                                  rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
                                    match assign k with
                                    | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k
                                      - μ)) ≤
                                    f64ValRat cjN) →
                                J (cjN, ()) m2 := fun cjN hP =>
                              hJ (cjN, ()) m2 (by sym => fsteps_nogrp; tactic => exact hP)
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · -- `diffHi > 0.0`
                                fcall hAddHi; rename_i cjN hAddH
                                fsteps_nogrp
                                tactic =>
                                  intro hcjNF
                                  have hshF : f64IsFinite shiftLo = true :=
                                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                                  have hdifF : f64IsFinite diffHi = true :=
                                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                                  obtain ⟨_, _, hshLe⟩ := hShiftAdd hshF
                                  obtain ⟨_, _, hdifGe⟩ := hDiffSub hdifF
                                  obtain ⟨_, _, hle⟩ := hAddH hcjNF
                                  have hlV : f64ValRat (lam0Ws[j.toNat]'(by omega)) = lam0 ⟨j.toNat,
                                    hjLt⟩ := by
                                    rw [hLamJ]; exact (hlamVal ⟨j.toNat, hjLt⟩).2
                                  have hcV : f64ValRat (cjWs[j.toNat]'(by omega)) = C ⟨j.toNat,
                                    hjLt⟩ := by
                                    dsimp only [C]; rw [hCjJ]
                                  have hgt0 : 0 < f64ValRat diffHi := by
                                    have hgt : fcmpLeaf .gt .d diffHi 0#64 = true := by assumption
                                    have := (fcmpLeaf_eq_rat_gt hdifF f64IsFinite_zero).mp hgt
                                    rw [f64ValRat_zero] at this; exact this
                                  rw [rangeSum_step (Nat.zero_le _) hjLt, hassU]
                                  have hmaxLe : max (0 : Rat) (C ⟨j.toNat, hjLt⟩ - lam0 ⟨j.toNat,
                                    hjLt⟩ - μ) ≤
                                      f64ValRat diffHi := by
                                    change (if (0 : Rat) ≤ C ⟨j.toNat, hjLt⟩ - lam0 ⟨j.toNat,
                                      hjLt⟩ - μ then
                                      C ⟨j.toNat, hjLt⟩ - lam0 ⟨j.toNat,
                                        hjLt⟩ - μ else 0) ≤ f64ValRat diffHi
                                    split <;> grind
                                  grind
                              · -- `!(diffHi > 0.0)`
                                tactic =>
                                  intro _
                                  have hshF : f64IsFinite shiftLo = true :=
                                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                                  have hdifF : f64IsFinite diffHi = true :=
                                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                                  obtain ⟨_, _, hshLe⟩ := hShiftAdd hshF
                                  obtain ⟨_, _, hdifGe⟩ := hDiffSub hdifF
                                  have hlV : f64ValRat (lam0Ws[j.toNat]'(by omega)) = lam0 ⟨j.toNat,
                                    hjLt⟩ := by
                                    rw [hLamJ]; exact (hlamVal ⟨j.toNat, hjLt⟩).2
                                  have hcV : f64ValRat (cjWs[j.toNat]'(by omega)) = C ⟨j.toNat,
                                    hjLt⟩ := by
                                    dsimp only [C]; rw [hCjJ]
                                  have hle0 : f64ValRat diffHi ≤ 0 := by
                                    have hng : fcmpLeaf .gt .d diffHi 0#64 = false := by assumption
                                    by_cases h : f64ValRat diffHi ≤ 0
                                    · exact h
                                    · exfalso
                                      have hpos : (0 : Rat) < f64ValRat diffHi := by grind
                                      have := (fcmpLeaf_eq_rat_gt hdifF f64IsFinite_zero).mpr
                                        (by rw [f64ValRat_zero]; exact hpos)
                                      rw [this] at hng; cases hng
                                  rw [rangeSum_step (Nat.zero_le _) hjLt, hassU]
                                  have hmax0 : max (0 : Rat) (C ⟨j.toNat, hjLt⟩ - lam0 ⟨j.toNat,
                                    hjLt⟩ - μ) = 0 := by
                                    change (if (0 : Rat) ≤ C ⟨j.toNat, hjLt⟩ - lam0 ⟨j.toNat,
                                      hjLt⟩ - μ then
                                      C ⟨j.toNat, hjLt⟩ - lam0 ⟨j.toNat, hjLt⟩ - μ else 0) = 0
                                    split <;> grind
                                  grind
                        · -- non-finite `diffHi`
                          tactic =>
                            exact hRetErr bwenErrDualNonfin ivNInfBits _
                              (by dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc)
                  · -- `s == FIXED0` (1u)
                    tactic =>
                      intro _
                      have hf0z : (curBs[j.toNat]'(by omega)).zeroExtend 32 = 1#32 := by assumption
                      have hf0 : curBs[j.toNat]'(by omega) = 1#8 :=
                        (bv8_zext32_eq_iff _ 1 (by decide)).mp hf0z
                      have hassF0 : assign ⟨j.toNat, hjLt⟩ = .fixed0 := by
                        dsimp only [assign, decodeAssign]; rw [← hCurJ, hf0]; rfl
                      rw [rangeSum_step (Nat.zero_le _) hjLt, hassF0]; grind
      · -- exit loop (`j = p`, `k1 > K`): fail closed
        tactic =>
          exact hRetErr bwenErrDualInfeas ivNInfBits _
            (by dsimp only [bwenErrDualInfeas, ivNInfBits]; framecalc)
      · -- exit loop (`j = p`, `k1 <= K`)
        ftactic =>
          have hjEq : j.toNat = P.p := by omega
          have hk1EqFull : k1BV.toNat = nodeFixed1Count assign := by
            rw [hk1Eq, hjEq, finCount_range_full]; rfl
          have hk1LeK : k1BV.toNat ≤ kBV.toNat := by
            have hng : ¬(kBV.toNat < k1BV.toNat) := by assumption
            omega
          rw [hjEq] at hFlLe hCjGe
          exact card_ndl_exit_wp Γ hAddLo hAddHi hSubLo hMulHi hL0Val hkLe hk1LeK hk1EqFull
            hConj hMuF hMuNN hDualFitLe hFlLe hCjGe hm2Exp hRetErr hQ

public theorem bwen_l0_card_node_dual_lower_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, bwenL0CardNodeDualLowerSpec xs m Q X →
      Func.wp Γ bwen_l0_card_node_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, kBV, muBit, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, thetaWs, cjWs, curBs, st0, R, hm, hVal, hL0Val,
      hlamLen, hthetaLen, hcjLen, hcurLen, _hcurLt, hkLe, hlamVal, hThetaFin, hConj, hQ⟩
  unfold Func.wp bwen_l0_card_node_dual_lower_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYVal : ∀ i : Fin P.n,
      f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧
      f64ValRat (pb.yWs.getD i.val 0#64) = P.y i :=
    hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmExp :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
          st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
            st0.cert.errCode,
          st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
          st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
          st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
         array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
         array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
         (if ps.nGroups = 0#64 then emp
          else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
               array (t := i32) ps.pGroupKind pb.gKindWs ⋆
               array64 ps.pGroupW pb.gWws) ⋆
         array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand thetaWs ⋆
         array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R)) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenL0CardStateMem
      BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hm
    simp only [List.cons_append, List.nil_append] at hm
    exact sep_cast hm (by ac_rfl)
  have hRetErr0 : ∀ (c : BwenCertOutStruct) (e d : BitVec 64) (mE : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr { st0 with cert := { c with D_lo := d, errCode := e } } ⋆
        array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) mE →
      Q (false, ()) mE := fun c e d mE hmE => hQ false _ mE hmE (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hErr0 : J () mem := by
        apply hJ () mem
        sym =>
          fsteps_nogrp
          tactic =>
            refine hRetErr0 st0.cert bwenErrDualNonfin ivNInfBits _ ?_
            unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenL0CardStateMem
              BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
            simp only [List.cons_append, List.nil_append]
            dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc
      clear hJ
      sym =>
        fsteps_nogrp
        -- finite `muBit >= 0.0`
        ftactic =>
          have hMuF : f64IsFinite muBit = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hMuNN : 0 ≤ f64ValRat muBit := (fcmpLeaf_ge_zero_iff hMuF).mp (by assumption)
          have hmDot :
              (cell64 (stPtr + 32#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 40#64) st0.cert.tmp_hi ⋆
                (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi] ⋆
                 array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount,
                   st0.cert.errCode] ⋆
                 array64 (stPtr + 72#64)
                   [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                     st0.pWork2n,
                    st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
                    st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
                 ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                 array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
                 array (t := i8) st0.pCurAssign curBs ⋆ R)) mem := by
            rw [cardStateMem_split_cert, bwenCertOutMem_split_tmp] at hm
            exact sep_cast hm (by ac_rfl)
          have hDotRead : ∀ mR,
              (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi] ⋆
               array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount,
                 st0.cert.errCode] ⋆
               array64 (stPtr + 72#64)
                 [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                   st0.pWork2n,
                  st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
                  st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
               ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
               array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
               array (t := i8) st0.pCurAssign curBs ⋆ R) mR →
              (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧
              (∃ Rb, (array64 st0.pThetaCand thetaWs ⋆ Rb) mR) := by
            intro mR hmR
            refine ⟨?_, ⟨array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi,
              st0.cert.rad_hi] ⋆
              array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount,
                st0.cert.errCode] ⋆
              array64 (stPtr + 72#64)
                [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                  st0.pWork2n,
                 st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
                 st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
              ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 st0.pCjBuf cjWs ⋆
              array (t := i8) st0.pCurAssign curBs ⋆ R, sep_cast hmR (by ac_rfl)⟩⟩
            unfold ProbMem BwenProbMem at hmR
            exact ⟨array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi] ⋆
              array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount,
                st0.cert.errCode] ⋆
              array64 (stPtr + 72#64)
                [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                  st0.pWork2n,
                 st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
                 st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
              array64 probPtr ps.toWords ⋆ array64 ps.pX pb.xWs ⋆
              array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
              array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
              (if ps.nGroups = 0#64 then emp
               else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                    array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                    array64 ps.pGroupW pb.gWws) ⋆
              array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand thetaWs ⋆
              array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R,
              sep_cast hmR (by ac_rfl)⟩
          clear hm hmExp
          refine head_wp_call (vs :=
            (ps.pY, st0.pThetaCand, ps.n, stPtr + 32#64, stPtr + 40#64, ())) rfl
            (hDot _ mem _ X ⟨pb.yWs, thetaWs, st0.cert.tmp_lo, st0.cert.tmp_hi, _, hmDot, hDotRead,
              by dsimp only; omega, by dsimp only; omega,
              by dsimp only; unfold bwenMaxDim at hPnMax; omega,
              fun okDot ytLo ytHi m1 hm1 hokDot => ?_⟩)
          let c1 : BwenCertOutStruct := { st0.cert with tmp_lo := ytLo, tmp_hi := ytHi }
          dsimp only at hm1
          have hm1Full :
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                BwenL0CardStateMem stPtr { st0 with cert := c1 } ⋆
                array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
                array (t := i8) st0.pCurAssign curBs ⋆ R) m1 := by
            rw [cardStateMem_split_cert, bwenCertOutMem_split_tmp]
            dsimp only [c1]
            exact sep_cast hm1 (by ac_rfl)
          cases okDot
          · clear hm1
            have hm1E :
                (array64 stPtr [c1.D_lo, c1.P_hi, c1.gap_hi, c1.rad_hi, c1.tmp_lo, c1.tmp_hi,
                  c1.certified, c1.screenedCount, c1.errCode, st0.pPoolPHi, st0.pPoolBeta,
                  st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf,
                  st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM, st0.poolLen, st0.minDLo,
                  st0.nodesExplored] ⋆
                 (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand thetaWs ⋆
                  array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R)) m1 := by
              unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords
                BwenCertOutStruct.toWords at hm1Full
              simp only [List.cons_append, List.nil_append] at hm1Full
              exact sep_cast hm1Full (by ac_rfl)
            clear hm1Full
            sym =>
              fsteps_nogrp
              tactic =>
                refine hRetErr0 c1 bwenErrDualNonfin ivNInfBits _ ?_
                unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
                simp only [List.cons_append, List.nil_append]
                dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc
          · obtain ⟨hytLoF, _, _, hytLe, _⟩ := hokDot rfl
            rw [dot_eq_prob_y (fun i => (hYVal i).2) hPn] at hytLe
            clear hm1Full
            sym =>
              fsteps_nogrp
              ftactic =>
                have hmNorm :
                    (cell64 (stPtr + 32#64) ytLo ⋆ cell64 (stPtr + 40#64) ytHi ⋆
                      array64 st0.pThetaCand thetaWs ⋆
                      (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi,
                        st0.cert.rad_hi] ⋆
                       array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount,
                         st0.cert.errCode] ⋆
                       array64 (stPtr + 72#64)
                         [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                           st0.pWork2n,
                          st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
                            st0.poolM,
                          st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
                       ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 st0.pCjBuf cjWs ⋆
                       array (t := i8) st0.pCurAssign curBs ⋆ R)) m1 := sep_cast hm1 (by ac_rfl)
                clear hm1
                refine head_wp_call (vs :=
                  (st0.pThetaCand, ps.n, stPtr + 32#64, stPtr + 40#64, ())) rfl
                  (hNorm (st0.pThetaCand, ps.n, stPtr + 32#64, stPtr + 40#64, ()) m1 _ X
                    ⟨thetaWs, ytLo, ytHi, _, hmNorm, by rw [hPn]; exact hthetaLen,
                    by unfold bwenMaxDim at hPnMax; omega,
                    fun okNorm ttLo ttHi m2 hm2 hokNorm => ?_⟩)
                let c2 : BwenCertOutStruct := { st0.cert with tmp_lo := ttLo, tmp_hi := ttHi }
                have hm2Full :
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      BwenL0CardStateMem stPtr { st0 with cert := c2 } ⋆
                      array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
                      array (t := i8) st0.pCurAssign curBs ⋆ R) m2 := by
                  rw [cardStateMem_split_cert, bwenCertOutMem_split_tmp]
                  dsimp only [c2]
                  exact sep_cast hm2 (by ac_rfl)
                have hm2E :
                    (array64 stPtr [c2.D_lo, c2.P_hi, c2.gap_hi, c2.rad_hi, c2.tmp_lo, c2.tmp_hi,
                      c2.certified, c2.screenedCount, c2.errCode, st0.pPoolPHi, st0.pPoolBeta,
                      st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf,
                      st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM, st0.poolLen, st0.minDLo,
                      st0.nodesExplored] ⋆
                     (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                       array64 st0.pThetaCand thetaWs ⋆
                      array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R)) m2 := by
                  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
                    at hm2Full
                  simp only [List.cons_append, List.nil_append] at hm2Full
                  exact sep_cast hm2Full (by ac_rfl)
                clear hm2
                cases okNorm
                · clear hm2Full
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine hRetErr0 c2 bwenErrDualNonfin ivNInfBits _ ?_
                      unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords
                        BwenCertOutStruct.toWords
                      simp only [List.cons_append, List.nil_append]
                      dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc
                · obtain ⟨_, httHiF, _, _, _, httGe⟩ := hokNorm rfl
                  rw [normSq_congr_dim hPn thetaWs] at httGe
                  sym =>
                    fsteps_nogrp
                    fcall hMulHi; rename_i halfTtHi hHalfMul
                    fcall hSubLo; rename_i dualFitLo hFitSub
                    fsteps_nogrp
                    · -- finite `dualFitLo` -> call `card_ndl_loop_wp`!
                      tactic =>
                        have hFitF : f64IsFinite dualFitLo = true :=
                          (f64IsFinite_iff_expMask _).mpr (by assumption)
                        obtain ⟨_, hHalfF, hFitLe⟩ := hFitSub hFitF
                        obtain ⟨_, _, hHalfGe⟩ := hHalfMul hHalfF
                        change f64ValRat 0x3fe0000000000000#64 * f64ValRat ttHi ≤ f64ValRat
                          halfTtHi at hHalfGe
                        rw [f64ValRat_half] at hHalfGe
                        exact card_ndl_loop_wp Γ hAddLo hAddHi hSubLo hSubHi hMulHi rfl hVal hL0Val
                          hlamLen hcjLen hcurLen hkLe hlamVal hThetaFin hConj hMuF hMuNN hFitF
                          (by grind) hm2Full hQ
                    · -- non-finite `dualFitLo`
                      tactic =>
                        refine hRetErr0 c2 bwenErrDualNonfin ivNInfBits _ ?_
                        unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords
                          BwenCertOutStruct.toWords
                        simp only [List.cons_append, List.nil_append]
                        dsimp only [bwenErrDualNonfin, ivNInfBits]; framecalc

/-! ## 4. `bwen_l0_card_screen_node_wp` (Simultaneous `FIXED0` & `FIXED1` Screening) -/

public theorem bwen_l0_card_screen_node_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) :
    ∀ xs m Q X, bwenL0CardScreenNodeSpec xs m Q X →
      Func.wp Γ bwen_l0_card_screen_node_body xs m Q X := by
  rintro ⟨lam0Ptr, assignPtr, cjPtr, pBV, muBit, gapHiBit, ⟨⟩⟩ mem Q X
    ⟨lam0Ws, cjWs, assignBs, R, hm, hp1, hpM, hlamL, hcjL, hassLe, _hassLt, hlamFin, hQ⟩
  unfold Func.wp bwen_l0_card_screen_node_body
  let p := pBV.toNat
  let a0 := decodeAssign p assignBs
  have hRetZero : Q (0#64, ()) mem :=
    hQ 0#64 assignBs mem rfl hm (fun _ => Or.inl rfl)
  sym =>
    fsteps_nogrp
    · -- finite `mu >= 0` & finite `gap_hi >= 0`: run screening loop
      ftactic =>
          have hMuF : f64IsFinite muBit = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hMuNN : 0 ≤ f64ValRat muBit := (fcmpLeaf_ge_zero_iff hMuF).mp (by assumption)
          have hGapF : f64IsFinite gapHiBit = true :=
            (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hGapNN : 0 ≤ f64ValRat gapHiBit := (fcmpLeaf_ge_zero_iff hGapF).mp (by assumption)
          refine wp_loop_inv (ts := [i64, i64])
            (fun (_fixedBV, jBV, ()) mL =>
              ∃ aCur : List (BitVec 8),
                (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aCur ⋆
                  array64 cjPtr cjWs ⋆ R) mL ∧
                aCur.length = assignBs.length ∧ jBV.toNat ≤ p ∧
                (∀ k : Nat, jBV.toNat ≤ k → k < p → aCur.getD k 0#8 = assignBs.getD k 0#8) ∧
                (∀ k : Fin p,
                  let a' := decodeAssign p aCur
                  a' k = a0 k ∨
                  (a0 k = .undec ∧ a' k = .fixed0 ∧
                   f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                   f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
                   f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                   f64ValRat (cjWs.getD k.val 0#64) + f64ValRat gapHiBit <
                     f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit) ∨
                  (a0 k = .undec ∧ a' k = .fixed1 ∧
                   f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                   f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
                   f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                   f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit + f64ValRat gapHiBit <
                     f64ValRat (cjWs.getD k.val 0#64))))
            (fun (_, jBV, ()) _ => p - jBV.toNat)
            (fun Jt hJt => ?_) (fun Jt (fixedBV, jBV, ()) mL hinvL ihL => ?_)
          · sym => fsteps; tactic => exact ⟨assignBs, hm, rfl, Nat.zero_le _, fun _ _ _ => rfl,
            fun _ => Or.inl rfl⟩
          · rcases hinvL with ⟨aCur, hmL, haL, hjLe, hTail, hSound⟩
            sym =>
              fsteps_nogrp
              · -- `j < p`: step into `if (assign[j] == UNDEC)` join `J (fixedNext)`
                fstep
                ftactic =>
                  have hjLt : jBV.toNat < p := by omega
                  have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hpM; omega)
                  have hCurJ : aCur[jBV.toNat]'(by omega) = assignBs.getD jBV.toNat 0#8 := by
                    rw [getElem_eq_getD aCur 0#8 (by omega) rfl]; exact hTail jBV.toNat
                      (Nat.le_refl _) hjLt
                  have hCjJ : cjWs[jBV.toNat]'(by omega) = cjWs.getD jBV.toNat 0#64 :=
                    getElem_eq_getD cjWs 0#64 (by omega) rfl
                  have hLamJ : lam0Ws[jBV.toNat]'(by omega) = lam0Ws.getD jBV.toNat 0#64 :=
                    getElem_eq_getD lam0Ws 0#64 (by omega) rfl
                  have hStep : ∀ (fN : BitVec 64) (aN : List (BitVec 8)) (mN : Mem 64),
                      (aN.length = assignBs.length ∧
                       (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aN ⋆
                         array64 cjPtr cjWs ⋆ R) mN ∧
                       (∀ k : Nat, jBV.toNat + 1 ≤ k → k < p →
                         aN.getD k 0#8 = assignBs.getD k 0#8) ∧
                       (∀ k : Fin p,
                         let a' := decodeAssign p aN
                         a' k = a0 k ∨
                         (a0 k = .undec ∧ a' k = .fixed0 ∧
                          f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                          f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
                          f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                          f64ValRat (cjWs.getD k.val 0#64) + f64ValRat gapHiBit <
                            f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit) ∨
                         (a0 k = .undec ∧ a' k = .fixed1 ∧
                          f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                          f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
                          f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                          f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit + f64ValRat gapHiBit
                            <
                            f64ValRat (cjWs.getD k.val 0#64)))) →
                      J (fN, ()) mN := by
                    intro fN aN mN ⟨haNL, hmN, hTailN, hSoundN⟩
                    apply hJ (fN, ()) mN
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hj1]; omega
                      · tactic => rw [hj1]; exact ⟨aN, hmN, haNL, by omega, hTailN, hSoundN⟩
                  have hKeep : J (fixedBV, ()) mL :=
                    hStep fixedBV aCur mL ⟨haL, hmL, fun k hk1 hk2 => hTail k (by omega) hk2,
                      hSound⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · -- `assign[j] == 0u`: inner `if (iv_is_finite(cj))` join!
                      fstep
                      ftactic =>
                        have hu0z : (aCur[jBV.toNat]'(by omega)).zeroExtend 32 = 0#32 := by
                          assumption
                        have hu0 : aCur[jBV.toNat]'(by omega) = 0#8 :=
                          (bv8_zext32_eq_iff _ 0 (by decide)).mp hu0z
                        have ha0U : a0 ⟨jBV.toNat, hjLt⟩ = .undec := by
                          dsimp only [a0, decodeAssign]; rw [← hCurJ, hu0]; rfl
                        have hStep2 : ∀ (fN : BitVec 64) (aN : List (BitVec 8)) (mN : Mem 64),
                            (aN.length = assignBs.length ∧
                             (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aN ⋆
                               array64 cjPtr cjWs ⋆ R) mN ∧
                             (∀ k : Nat, jBV.toNat + 1 ≤ k → k < p →
                               aN.getD k 0#8 = assignBs.getD k 0#8) ∧
                             (∀ k : Fin p,
                               let a' := decodeAssign p aN
                               a' k = a0 k ∨
                               (a0 k = .undec ∧ a' k = .fixed0 ∧
                                f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                                f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
                                f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                                f64ValRat (cjWs.getD k.val 0#64) + f64ValRat gapHiBit <
                                  f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit) ∨
                               (a0 k = .undec ∧ a' k = .fixed1 ∧
                                f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                                f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
                                f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                                f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit + f64ValRat
                                  gapHiBit <
                                  f64ValRat (cjWs.getD k.val 0#64)))) →
                            J (fN, ()) mN := fun fN aN mN hP =>
                          hJ (fN, ()) mN (by sym => fsteps_nogrp; tactic => exact hStep fN aN mN hP)
                        have hKeep2 : J (fixedBV, ()) mL :=
                          hStep2 fixedBV aCur mL ⟨haL, hmL, fun k hk1 hk2 => hTail k (by omega) hk2,
                            hSound⟩
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · -- `cj` finite -> call `f64_add_hi(cj, gap_hi)`, `f64_add_lo(lam0[j], mu
                            fcall hAddHi; rename_i lhsHi hLhsAdd
                            fsteps_nogrp
                            fcall hAddLo; rename_i rhsLo hRhsAdd
                            fstep
                            ftactic =>
                              have hcjF : f64IsFinite (cjWs[jBV.toNat]'(by omega)) = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hStep3 : ∀ (fN : BitVec 64) (aN : List (BitVec 8)) (mN : Mem 64),
                                  (aN.length = assignBs.length ∧
                                   (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr aN ⋆
                                     array64 cjPtr cjWs ⋆ R) mN ∧
                                   (∀ k : Nat, jBV.toNat + 1 ≤ k → k < p →
                                     aN.getD k 0#8 = assignBs.getD k 0#8) ∧
                                   (∀ k : Fin p,
                                     let a' := decodeAssign p aN
                                     a' k = a0 k ∨
                                     (a0 k = .undec ∧ a' k = .fixed0 ∧
                                      f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                                      f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
                                      f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                                      f64ValRat (cjWs.getD k.val 0#64) + f64ValRat gapHiBit <
                                        f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit) ∨
                                     (a0 k = .undec ∧ a' k = .fixed1 ∧
                                      f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                                      f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
                                      f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                                      f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat muBit +
                                        f64ValRat gapHiBit <
                                        f64ValRat (cjWs.getD k.val 0#64)))) →
                                  J (fN, ()) mN := by
                                intro fN aN mN hP
                                refine hJ (fN, ()) mN ?_; clear hJ
                                sym => fsteps_nogrp; tactic => exact hStep2 fN aN mN hP
                              have hKeep3 : J (fixedBV, ()) mL :=
                                hStep3 fixedBV aCur mL ⟨haL, hmL,
                                  fun k hk1 hk2 => hTail k (by omega) hk2, hSound⟩
                              clear hJ
                              sym =>
                                fstep
                                ftactic =>
                                  have hDoFix1 : J () mL := by
                                    apply hJ () mL
                                    sym =>
                                      fsteps_nogrp
                                      fcall hAddHi; rename_i rhsHi hRhsHiAdd
                                      fsteps_nogrp
                                      fcall hAddHi; rename_i cutHi hCutHiAdd
                                      fstep
                                      ftactic =>
                                        have hStep4 : ∀ (fN : BitVec 64) (aN : List (BitVec 8)) (mN
                                          : Mem 64),
                                            (aN.length = assignBs.length ∧
                                             (array64 lam0Ptr lam0Ws ⋆ array (t :=
                                               i8) assignPtr aN ⋆
                                               array64 cjPtr cjWs ⋆ R) mN ∧
                                             (∀ k : Nat, jBV.toNat + 1 ≤ k → k < p →
                                               aN.getD k 0#8 = assignBs.getD k 0#8) ∧
                                             (∀ k : Fin p,
                                               let a' := decodeAssign p aN
                                               a' k = a0 k ∨
                                               (a0 k = .undec ∧ a' k = .fixed0 ∧
                                                f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                                                f64IsFinite gapHiBit = true ∧
                                                  0 ≤ f64ValRat gapHiBit ∧
                                                f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                                                f64ValRat (cjWs.getD k.val 0#64) + f64ValRat
                                                  gapHiBit <
                                                  f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat
                                                    muBit) ∨
                                               (a0 k = .undec ∧ a' k = .fixed1 ∧
                                                f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
                                                f64IsFinite gapHiBit = true ∧
                                                  0 ≤ f64ValRat gapHiBit ∧
                                                f64IsFinite (cjWs.getD k.val 0#64) = true ∧
                                                f64ValRat (lam0Ws.getD k.val 0#64) + f64ValRat
                                                  muBit + f64ValRat gapHiBit <
                                                  f64ValRat (cjWs.getD k.val 0#64)))) →
                                            J (fN, ()) mN := by
                                          intro fN aN mN hP
                                          refine hJ (fN, ()) mN ?_; clear hJ
                                          sym => fsteps_nogrp; tactic => exact hStep3 fN aN mN hP
                                        have hKeep4 : J (fixedBV, ()) mL :=
                                          hJ (fixedBV,
                                            ()) mL (by sym => fsteps_nogrp; tactic => exact hKeep3)
                                        clear hJ
                                        sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              have hrhsHiF : f64IsFinite rhsHi = true :=
                                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                                              have hcutF : f64IsFinite cutHi = true :=
                                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                                              have hltBV : fcmpLeaf .lt .d cutHi
                                                (cjWs[jBV.toNat]'(by omega)) = true := by
                                                assumption
                                              have hltRat :=
                                                (fcmpLeaf_eq_rat_lt hcutF hcjF).mp hltBV
                                              obtain ⟨_, _, hrhsHiGe⟩ := hRhsHiAdd hrhsHiF
                                              obtain ⟨_, _, hcutGe⟩ := hCutHiAdd hcutF
                                              refine hStep4 (fixedBV + 1) (aCur.set jBV.toNat 2#8)
                                                _ ⟨by simp [haL], by framecalc, ?_, ?_⟩
                                              · intro k hk1 hk2
                                                rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                                                have hne : k ≠ jBV.toNat := by omega
                                                simp only [hne,
                                                  ↓reduceIte]; exact hTail k (by omega) hk2
                                              · intro k
                                                by_cases hkj : k.val = jBV.toNat
                                                · have hkf : k = ⟨jBV.toNat, hjLt⟩ := Fin.ext hkj
                                                  subst hkf
                                                  refine Or.inr (Or.inr ⟨ha0U, ?_, hMuF, hMuNN,
                                                    hGapF, hGapNN,
                                                    by rw [← hCjJ]; exact hcjF, ?_⟩)
                                                  · dsimp only [decodeAssign]
                                                    rw [list_set_getD_eq _ _ _ _ _ (by omega)];
                                                      simp [decodeNodeState]
                                                  · rw [← hCjJ, ← hLamJ]; grind
                                                · have heq : decodeAssign p (aCur.set jBV.toNat
                                                  2#8) k = decodeAssign p aCur k := by
                                                    dsimp only [decodeAssign]
                                                    rw [list_set_getD_eq _ _ _ _ _ (by omega)];
                                                      simp [hkj]
                                                  dsimp only; rw [heq]; exact hSound k
                                          · tactic => exact hKeep4
                                          · tactic => exact hKeep4
                                          · tactic => exact hKeep4
                                  clear hJ
                                  sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      have hlhsF : f64IsFinite lhsHi = true :=
                                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                                      have hrhsF : f64IsFinite rhsLo = true :=
                                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                                      have hltBV : fcmpLeaf .lt .d lhsHi rhsLo = true := by
                                        assumption
                                      have hltRat := (fcmpLeaf_eq_rat_lt hlhsF hrhsF).mp hltBV
                                      obtain ⟨_, _, hlhsGe⟩ := hLhsAdd hlhsF
                                      obtain ⟨_, _, hrhsLe⟩ := hRhsAdd hrhsF
                                      refine hStep3 (fixedBV + 1) (aCur.set jBV.toNat 1#8) _ ⟨by
                                        simp [haL], by framecalc, ?_, ?_⟩
                                      · intro k hk1 hk2
                                        rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                                        have hne : k ≠ jBV.toNat := by omega
                                        simp only [hne, ↓reduceIte]; exact hTail k (by omega) hk2
                                      · intro k
                                        by_cases hkj : k.val = jBV.toNat
                                        · have hkf : k = ⟨jBV.toNat, hjLt⟩ := Fin.ext hkj
                                          subst hkf
                                          refine Or.inr (Or.inl ⟨ha0U, ?_, hMuF, hMuNN, hGapF,
                                            hGapNN,
                                            by rw [← hCjJ]; exact hcjF, ?_⟩)
                                          · dsimp only [decodeAssign]
                                            rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp
                                              [decodeNodeState]
                                          · rw [← hCjJ, ← hLamJ]; grind
                                        · have heq : decodeAssign p (aCur.set jBV.toNat 1#8) k =
                                          decodeAssign p aCur k := by
                                            dsimp only [decodeAssign]
                                            rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp [hkj]
                                          dsimp only; rw [heq]; exact hSound k
                          · tactic => exact hKeep2
                    · tactic => exact hKeep
              · -- exit screening loop (`j = p`): return `fixed`!
                tactic => exact hQ fixedBV aCur mL haL hmL hSound
    · tactic => exact hRetZero
    · tactic => exact hRetZero
    · tactic => exact hRetZero
    · tactic => exact hRetZero

#assert_std3 bwen_l0_card_compute_conj_wp
#assert_std3 bwen_l0_card_select_mu_wp
#assert_std3 bwen_l0_card_node_dual_lower_wp
#assert_std3 bwen_l0_card_screen_node_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DualAndScreen
