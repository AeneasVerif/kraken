/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafPrimalKMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualMathComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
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
# `NumOpt.Proofs.L0Card.LeafPrimalKComp`: Support-`K` Outward Primal Upper Bound Completeness

Proves tight support-`K` outward-rounding completeness (`<= std3`, zero `sorry`, zero
`maxHeartbeats`, zero `ac_rfl`) for the sparse column-major interval `bwen_l0_card_primal_upper`.
Works for all `0 ≤ K ≤ P.p`, `supportCount β ≤ K`, and all `Rg.ρMin ≥ 0` (including `ρ = 0` Pure
BSS), exporting `bwen_l0_card_primal_upper_k_comp_wp` with BOTH `l0LeafPrimalFpErrK` AND
`l0CardPrimalFpErr`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Framing Helpers & `c0_subexpr!` Slices for `bwen_l0_card_primal_upper` -/

private def CardPuCMem (probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs rLoWs rHiWs : List (BitVec 64))
    (out : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
    array64 work2nPtr rLoWs ⋆ array64 (work2nPtr + ps.n * 8#64) rHiWs ⋆
    array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi, out.tmp_lo, out.tmp_hi,
      out.certified, out.screenedCount, out.errCode] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    ((if ps.nGroups = 0#64 then emp
      else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
           array (t := i32) ps.pGroupKind pb.gKindWs ⋆
           array64 ps.pGroupW pb.gWws) ⋆ R)

private theorem cardPuCMem_rejoin {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hrL : rLoWs.length = ps.n.toNat) (hnLt : ps.n.toNat ≤ bwenMaxDim)
    (hm : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr (rLoWs ++ rHiWs) ⋆ BwenCertOutMem outPtr out ⋆ R) m := by
  have haddr : work2nPtr + BitVec.ofNat 64 (8 * rLoWs.length) = work2nPtr + ps.n * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold bwenMaxDim at hnLt
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrL]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold CardPuCMem at hm
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_append, haddr]; exact sep_cast hm (by sep_perm)

private theorem puC_col_split {pX : BitVec 64} {xWs : List (BitVec 64)} {n p : Nat}
    {jBV nBV : BitVec 64} (hlen : xWs.length = n * p) (hj : jBV.toNat < p)
    (hnEq : nBV.toNat = n) (hn : n ≤ bwenMaxDim) (hp : p ≤ l0CardMaxP) :
    array64 pX xWs =
      (array64 (pX + jBV * nBV * 8#64) ((xWs.drop (jBV.toNat * n)).take n) ⋆
        (array64 pX (xWs.take (jBV.toNat * n)) ⋆
          array64 (pX + jBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
            ((xWs.drop (jBV.toNat * n)).drop n))) := by
  have hjn_le : jBV.toNat * n ≤ xWs.length := by
    rw [hlen, Nat.mul_comm]; exact Nat.mul_le_mul_left n (Nat.le_of_lt hj)
  have hjn_n_le : jBV.toNat * n + n ≤ xWs.length := by
    rw [hlen, show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul _ _).symm,
      Nat.mul_comm n p]
    exact Nat.mul_le_mul_right n hj
  have haddr : pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = pX + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold bwenMaxDim at hn; unfold l0CardMaxP at hp
    have hjn_lt : jBV.toNat * n < 2 ^ 35 := by
      have : jBV.toNat * n ≤ 16384 * 1048576 := Nat.mul_le_mul (by omega) hn; omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at pX xWs (jBV.toNat * n) hjn_le,
    array64_split_at (pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xWs.drop (jBV.toNat * n)) n (by simp; omega), haddr]; sep_perm

private theorem puC_list_set_getD {α : Type} (l : List α) (d : α) (i j : Nat) (v : α)
    (hi : i < l.length) :
    (l.set i v).getD j d = if j = i then v else l.getD j d := by
  by_cases hji : j = i
  · subst hji; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  · simp [hji, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]

private theorem bwen_penCoord_zero {n p : Nat} (B : BwenProblem n p) (k : Fin p) :
    B.penCoord k 0 = 0 := by
  unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq; simp; grind

private c0_subexpr! cardPuCMainSub from bwen_l0_card_primal_upper_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]
private c0_subexpr! cardPuCColSub from cardPuCMainSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_group 1]
private c0_subexpr! cardPuCPenSub from cardPuCColSub at
  [to_group 1, body 0, to_jnz 1, jnzF]
private c0_subexpr! cardPuCFitSub from cardPuCMainSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

/-! ## 2. Modular Completeness WPs for `cardPuCFitSub`, `cardPuCPenSub`, `cardPuCColSub`, Entry -/

private theorem card_pu_fit_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr nBV rHiPtr penHi l0Hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat} {K : Nat}
    {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hnBV : nBV = ps.n) (hrHiDef : rHiPtr = work2nPtr + ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hCard : supportCount (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) ≤ K)
    (hrLoL : rLoWs.length = P.n) (hrHiL : rHiWs.length = P.n)
    (hResEnc : ∀ i : Fin P.n,
      let rEx := (P.toBwenProblem loVal hiVal hlo hhi hcurv).res
        (fun j => f64ValRat (betaWs.getD j.val 0#64)) i
      f64IsFinite (rLoWs.getD i.val 0#64) = true ∧ f64IsFinite (rHiWs.getD i.val 0#64) = true ∧
      rEx - (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ f64ValRat (rLoWs.getD i.val 0#64) ∧
      f64ValRat (rLoWs.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHiWs.getD i.val 0#64) ∧
      f64ValRat (rHiWs.getD i.val 0#64) ≤ rEx + (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)
    (hPenF : f64IsFinite penHi = true) (hl0F : f64IsFinite l0Hi = true)
    (hPenExUb : finSum (fun k : Fin P.p => (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
        (f64ValRat (betaWs.getD k.val 0#64))) ≤ (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExUb : finSum (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ (K : Rat) * M_lam0)
    (hPenLo : finSum (fun k : Fin P.p => (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
        (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penHi)
    (hPenHi : f64ValRat penHi ≤ finSum (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) + (K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : finSum (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi)
    (hl0Hi : f64ValRat l0Hi ≤ finSum (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) + (K : Rat) *
          puL0Step K M_lam0)
    (hPenNZ : f64ValRat penHi ≠ 0 → 1 ≤ K)
    (hm0 : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out0 R m0)
    (hQ : ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      f64IsFinite out'.P_hi = true → P.BoxFeas β →
      unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi →
      f64ValRat out'.P_hi ≤ pow2Z 890 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β +
        l0LeafPrimalFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β + l0CardPrimalFpErr Rg M_lam0 →
      Q (true, ()) m') :
    wp Γ Q X (cardPuCFitSub work2nPtr outPtr nBV rHiPtr penHi l0Hi) m0 := by
  subst hnBV hrHiDef
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
  have hhalfV : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
  have hhalfF : f64IsFinite (4602678819172646912 : BitVec 64) = true := f64IsFinite_half
  have hPBox : P.BoxFeas β := fun j => by
    have ⟨h1, h2⟩ := hBox j; rw [hlo j, hhi j]; exact ⟨h1, h2⟩
  have hResBd : ∀ i : Fin P.n, (B.res β i).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β := fun i => by
    have h := pu_partial_res_abs_le Rg hBox hCard i P.p
    rwa [rangeSum_full_eq] at h
  unfold CardPuCMem at hm0
  unfold cardPuCFitSub
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (i, fitHi, ()) => i.toNat ≤ P.n ∧ f64IsFinite fitHi = true ∧
      rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) ≤ f64ValRat fitHi ∧
      f64ValRat fitHi ≤ rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) +
        (i.toNat : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
          puFitAddStep P.n K Rg.M_X Rg.M_y Rg.M_β))
    (fun (i, _, ()) => P.n - i.toNat)
    (fun Jt hJt => by
      sym => fsteps; tactic =>
        refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_, ?_⟩
        · rw [hz0, show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq]; exact Rat.le_refl
        · rw [hz0, show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq]; grind)
    (fun Jt (i, fitHi, ()) ⟨hiLe, hfitF, hfitLo, hfitHi⟩ ihT => ?_)
  sym =>
    fsteps_nogrp
    · fstep
      ftactic =>
        have hiLt : i.toNat < P.n := by omega
        have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
        let iF : Fin P.n := ⟨i.toNat, hiLt⟩
        have hrloE := getElem_eq_getD rLoWs 0#64 (show i.toNat < rLoWs.length by omega) rfl
        have hrhiE := getElem_eq_getD rHiWs 0#64 (show i.toNat < rHiWs.length by omega) rfl
        obtain ⟨hloF, hhiF, hlo1, hlo2, hhi1, hhi2⟩ := hResEnc iF
        have hFitExNN : 0 ≤ rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) :=
          finSum_nonneg fun k => by split; exact ratSq_nonneg _; exact Rat.le_refl
        have hFitExUb : rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) ≤
            (i.toNat : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) := by
          have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
          have h1 : rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (B.res β k)) ≤
              finSum (fun k : Fin P.n => if decide (k.val < i.toNat) then
                ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) else 0) :=
            finSum_le fun k => by
              by_cases hk : k.val < i.toNat
              · simp only [hk, Nat.zero_le, and_self, decide_true, ↓reduceIte]
                exact rat_sq_le_sq_of_abs_le
                  (by rw [rat_abs_eq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β)]
                      simp only [hMrNN, ↓reduceIte]; exact hResBd k)
              · simp [hk]
          rw [finSum_ite_bool_const] at h1
          have hc : finCount (fun k : Fin P.n => decide (k.val < i.toNat)) = i.toNat := by
            have hfc : ∀ m ≤ P.n, finCount (fun k : Fin P.n => decide (k.val < m)) = m := by
              intro m hm; induction m with
              | zero =>
                rw [finCount_congr (g := fun _ => false) (fun _ => by simp)]
                exact finCount_false
              | succ m ihm =>
                have hst := finCount_range_step (p := P.n) (fun _ => true) (j := m) (by omega)
                simp only [Bool.and_true, ↓reduceIte] at hst; rw [hst, ihm (by omega)]
            exact hfc i.toNat (by omega)
          rw [hc] at h1; exact h1
        have hJra : ∀ ra : BitVec 64,
            (f64IsFinite ra = true ∧
              f64ValRat ra = if (f64ValRat (rLoWs.getD i.toNat 0#64)).abs >
                (f64ValRat (rHiWs.getD i.toNat 0#64)).abs then
                (f64ValRat (rLoWs.getD i.toNat 0#64)).abs else
                (f64ValRat (rHiWs.getD i.toNat 0#64)).abs) →
            J (ra, ()) m0 := fun ra ⟨hraF, hraDef⟩ => by
          have ⟨_, hra950, hSqK⟩ := pu_fit_step_math Rg hPnMax hPpMax hKp hiLt (hResBd iF)
            hlo1 hlo2 hhi1 hhi2 hraDef hFitExNN hFitExUb hfitLo hfitHi
          refine hJ (ra, ()) m0 ?_
          sym =>
            ftactic =>
              refine head_wp_call (vs := (ra, ra, ())) rfl
                (hMulHi (ra, ra, ()) m0 _ X ⟨hraF, hraF, hra950, fun sqW hsqF hsq1 hsq2 => ?_⟩)
              have ⟨hFit950, hFitK⟩ := hSqK (f64ValRat sqW) hsq1 hsq2
              refine head_wp_call (vs := (fitHi, sqW, ())) rfl
                (hAddHi (fitHi, sqW, ()) m0 _ X
                  ⟨hfitF, hsqF, hFit950, fun fitN hfitNF hfn1 hfn2 => ?_⟩)
              have ⟨hN1, hN2⟩ := hFitK (f64ValRat fitN) hfn1 hfn2
              have hfinM : (fitN &&& 9218868437227405312#64) ≠ 9218868437227405312#64 :=
                (f64IsFinite_iff_expMask _).mp hfitNF
              sym =>
                fsteps_nogrp
                · tactic => rw [hi1]; omega
                · tactic =>
                    rw [hi1, rangeSum_step (Nat.zero_le _) hiLt]
                    exact ⟨by omega, hfitNF, hN1, hN2⟩
        clear hJ
        have halF : f64IsFinite (rLoWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
            true := by
          change f64IsFinite (rLoWs[i.toNat]'(by omega) &&& 0x7FFFFFFFFFFFFFFF#64) = true
          rw [f64IsFinite_fabs, hrloE]; exact hloF
        have hahF : f64IsFinite (rHiWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
            true := by
          change f64IsFinite (rHiWs[i.toNat]'(by omega) &&& 0x7FFFFFFFFFFFFFFF#64) = true
          rw [f64IsFinite_fabs, hrhiE]; exact hhiF
        have halV : f64ValRat (rLoWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
            (f64ValRat (rLoWs.getD i.toNat 0#64)).abs := by
          change f64ValRat (rLoWs[i.toNat]'(by omega) &&& 0x7FFFFFFFFFFFFFFF#64) = _
          rw [f64ValRat_fabs, hrloE]
        have hahV : f64ValRat (rHiWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
            (f64ValRat (rHiWs.getD i.toNat 0#64)).abs := by
          change f64ValRat (rHiWs[i.toNat]'(by omega) &&& 0x7FFFFFFFFFFFFFFF#64) = _
          rw [f64ValRat_fabs, hrhiE]
        sym =>
          fsteps_nogrp
          · tactic =>
              have hgt := (fcmpLeaf_eq_rat_gt halF hahF).mp (by assumption)
              rw [halV, hahV] at hgt
              exact ⟨halF, by simp only [hgt, ↓reduceIte]; exact halV⟩
          · tactic =>
              have hng : ¬(f64ValRat (rHiWs[i.toNat]'(by omega) &&&
                  (9223372036854775807 : BitVec 64)) <
                  f64ValRat (rLoWs[i.toNat]'(by omega) &&&
                    (9223372036854775807 : BitVec 64))) := fun h => by
                have h1 := (fcmpLeaf_eq_rat_gt halF hahF).mpr h
                have h2 : fcmpLeaf .gt .d
                    (rLoWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64))
                    (rHiWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
                    false := by assumption
                rw [h1] at h2; cases h2
              rw [halV, hahV] at hng
              exact ⟨hahF, by simp only [hng, ↓reduceIte]; exact hahV⟩
    · ftactic =>
        have hiEq : i.toNat = P.n := by omega
        rw [hiEq, rangeSum_full_eq] at hfitLo hfitHi
        have hFitExNN : 0 ≤ finSum (fun k : Fin P.n => ratSq (B.res β k)) :=
          finSum_nonneg fun k => ratSq_nonneg _
        have hFitExUb : finSum (fun k : Fin P.n => ratSq (B.res β k)) ≤
            (P.n : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) := by
          have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
          rw [← finSum_const (n := P.n)]
          exact finSum_le fun k => rat_sq_le_sq_of_abs_le
            (by rw [rat_abs_eq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β)]
                simp only [hMrNN, ↓reduceIte]; exact hResBd k)
        have hPenExNN : 0 ≤ finSum (fun k : Fin P.p => B.penCoord k (β k)) :=
          finSum_nonneg fun k => by
            have hpp : 0 ≤ ratPosPart (β k) := by
              unfold ratPosPart; by_cases h : 0 ≤ β k <;> simp only [h, ↓reduceIte] <;> grind
            have hnp : 0 ≤ ratNegPart (β k) := by
              unfold ratNegPart; by_cases h : β k ≤ 0 <;> simp only [h, ↓reduceIte] <;> grind
            unfold BwenProblem.penCoord
            have := Rat.mul_nonneg (Rg.hlamNN k).1 hpp
            have := Rat.mul_nonneg (Rg.hlamNN k).2 hnp
            have := Rat.mul_nonneg (rat_div_nonneg (B.hrho k) (by decide : (0 : Rat) < 2))
              (ratSq_nonneg (β k)); grind
        have hL0ExNN : 0 ≤ finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) :=
          finSum_nonneg fun k => by split; exact Rat.le_refl; exact (hl0.2.2.2 k).2.2
        have hUniEq : unifiedL0Obj P lam0 β =
            (1 / 2) * finSum (fun k : Fin P.n => ratSq (B.res β k)) +
              finSum (fun k : Fin P.p => B.penCoord k (β k)) +
              finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) := by
          unfold unifiedL0Obj normSq
          have hres : P.res β = B.res β := rfl
          have hpen : (fun k => P.penCoord k (β k)) = (fun k => B.penCoord k (β k)) := rfl
          rw [finSum_add, hres, hpen]; grind
        have hComb := fun (halfFit bwenHi pHi : Rat) =>
          pu_final_combine_math Rg P.hn.1 hPnMax hPpMax hKp hMl0NN hMl0200
            (halfFit := halfFit) (bwenHi := bwenHi) (pHi := pHi)
            hFitExNN hFitExUb hPenExNN hPenExUb hL0ExNN hl0ExUb
            hfitLo hfitHi hPenLo hPenHi hl0Lo hl0Hi hPenNZ
        have hhalfV' : f64ValRat 4602678819172646912#64 = 1 / 2 := f64ValRat_half
        have hhalfF' : f64IsFinite 4602678819172646912#64 = true := f64IsFinite_half
        have hHalf950 : (f64ValRat 4602678819172646912#64 * f64ValRat fitHi).abs ≤
            pow2Z 950 := by rw [hhalfV']; exact (hComb 0 0 0).1
        refine head_wp_call (vs := (4602678819172646912#64, fitHi, ())) rfl
          (hMulHi (4602678819172646912#64, fitHi, ()) m0 _ X
            ⟨hhalfF', hfitF, hHalf950, fun halfW hHalfF hHalf1 hHalf2 => ?_⟩)
        rw [hhalfV'] at hHalf1 hHalf2
        sym =>
          fstep
          ftactic =>
            have hJbwen : ∀ bwenW : BitVec 64,
                (f64IsFinite bwenW = true ∧
                  (f64ValRat penHi ≠ 0 → f64ValRat halfW + f64ValRat penHi ≤ f64ValRat bwenW ∧
                    f64ValRat bwenW ≤ f64ValRat halfW + f64ValRat penHi +
                      4 * u64 * (f64ValRat halfW + f64ValRat penHi).abs + 4 * eta64) ∧
                  (f64ValRat penHi = 0 → f64ValRat bwenW = f64ValRat halfW)) →
                J (bwenW, ()) m0 := fun bwenW ⟨hbwenF, hBw1, hBw2⟩ => by
              refine hJ (bwenW, ()) m0 ?_
              sym =>
                fstep
                ftactic =>
                  have hJpHi : ∀ pHiW : BitVec 64,
                      (f64IsFinite pHiW = true ∧
                        (f64ValRat l0Hi ≠ 0 → f64ValRat bwenW + f64ValRat l0Hi ≤ f64ValRat pHiW ∧
                          f64ValRat pHiW ≤ f64ValRat bwenW + f64ValRat l0Hi +
                            4 * u64 * (f64ValRat bwenW + f64ValRat l0Hi).abs + 4 * eta64) ∧
                        (f64ValRat l0Hi = 0 → f64ValRat pHiW = f64ValRat bwenW)) →
                      J (pHiW, ()) m0 := fun pHiW ⟨hpF, hp1, hp2⟩ => by
                    have hfinM : (pHiW &&& 9218868437227405312#64) ≠ 9218868437227405312#64 :=
                      (f64IsFinite_iff_expMask _).mp hpF
                    have hFinRes := (((hComb (f64ValRat halfW) (f64ValRat bwenW)
                      (f64ValRat pHiW)).2 hHalf1 hHalf2).2 hBw1 hBw2).2 hp1 hp2
                    refine hJ (pHiW, ()) m0 ?_
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        rw [← hUniEq] at hFinRes
                        refine hQ (rLoWs ++ rHiWs) { out0 with P_hi := pHiW } _
                          (by simp [hrLoL, hrHiL]; omega)
                          (cardPuCMem_rejoin (by omega) (by omega) ?_)
                          hpF hPBox hFinRes.1 hFinRes.2.1 hFinRes.2.2.1 hFinRes.2.2.2
                        unfold CardPuCMem; framecalc
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hl0Ne : f64ValRat l0Hi ≠ 0 :=
                          (fcmpLeaf_ne_zero_iff hl0F).mp (by assumption)
                        have h950 := (((hComb (f64ValRat halfW) (f64ValRat bwenW) 0).2
                          hHalf1 hHalf2).2 hBw1 hBw2).1 hl0Ne
                        refine head_wp_call (vs := (bwenW, l0Hi, ())) rfl
                          (hAddHi (bwenW, l0Hi, ()) m0 _ X
                            ⟨hbwenF, hl0F, h950, fun pHiW hpF hp1 hp2 => ?_⟩)
                        exact hJpHi pHiW ⟨hpF, fun _ => ⟨hp1, hp2⟩, fun h0 => absurd h0 hl0Ne⟩
                    · tactic =>
                        have hl0Z : f64ValRat l0Hi = 0 := val_zero_of_not_ne hl0F (by assumption)
                        exact ⟨hbwenF, fun h => absurd hl0Z h, fun _ => rfl⟩
            clear hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hpenNe : f64ValRat penHi ≠ 0 :=
                    (fcmpLeaf_ne_zero_iff hPenF).mp (by assumption)
                  have h950 := ((hComb (f64ValRat halfW) 0 0).2 hHalf1 hHalf2).1 hpenNe
                  refine head_wp_call (vs := (halfW, penHi, ())) rfl
                    (hAddHi (halfW, penHi, ()) m0 _ X
                      ⟨hHalfF, hPenF, h950, fun bwenW hbF hb1 hb2 => ?_⟩)
                  exact hJbwen bwenW ⟨hbF, fun _ => ⟨hb1, hb2⟩, fun h0 => absurd h0 hpenNe⟩
              · tactic =>
                  have hpenZ : f64ValRat penHi = 0 := val_zero_of_not_ne hPenF (by assumption)
                  exact ⟨hHalfF, fun h => absurd hpenZ h, fun _ => rfl⟩

private theorem card_pu_pen_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr j penHi l0Hi bjW i : BitVec 64}
    {Jcol : Cont [i64, f64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat} {K c : Nat}
    {lam0Ws betaWs rL1 rH1 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mI : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hcLt : c < K) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ k : Fin P.p, lam0 k ≤ M_lam0)
    (hlamLen : lam0Ws.length = P.p) (hjLt : j.toNat < P.p)
    (hlamVal : ∀ k : Fin P.p,
      f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧ f64ValRat (lam0Ws.getD k.val 0#64) = lam0 k)
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hbjF : f64IsFinite bjW = true)
    (hbjV : f64ValRat bjW = f64ValRat (betaWs.getD j.toNat 0#64))
    (hbjNe0 : f64ValRat (betaWs.getD j.toNat 0#64) ≠ 0)
    (hpenF : f64IsFinite penHi = true) (hl0F : f64IsFinite l0Hi = true)
    (hpenExUb : rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ (c : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExUb : rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ (c : Rat) * M_lam0)
    (hpenLo : rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penHi)
    (hpenHi : f64ValRat penHi ≤ rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) + (c : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi)
    (hl0Hi : f64ValRat l0Hi ≤ rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) + (c : Rat) *
          puL0Step K M_lam0)
    (hmBack : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rL1 rH1
      out0 R mI)
    (hNext : ∀ (penN l0N : BitVec 64),
      (f64IsFinite penN = true ∧ f64IsFinite l0N = true ∧
       rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
           (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penN ∧
       f64ValRat penN ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
           (f64ValRat (betaWs.getD k.val 0#64))) +
         ((c + 1 : Nat) : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ ∧
       rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0N ∧
       f64ValRat l0N ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) +
         ((c + 1 : Nat) : Rat) * puL0Step K M_lam0) →
      Jcol (i, penN, l0N, ()) mI) :
    wp Γ Q X (cardPuCPenSub probPtr lam0Ptr outPtr j penHi l0Hi bjW (Jcol, ()) i) mI := by
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlpE := getElem_eq_getD pb.lpWs 0#64 (show j.toNat < pb.lpWs.length by omega) rfl
  have hlnE := getElem_eq_getD pb.lnWs 0#64 (show j.toNat < pb.lnWs.length by omega) rfl
  have hrhoE := getElem_eq_getD pb.rhoWs 0#64 (show j.toNat < pb.rhoWs.length by omega) rfl
  have hlamE := getElem_eq_getD lam0Ws 0#64 (show j.toNat < lam0Ws.length by omega) rfl
  have hlpF : f64IsFinite (pb.lpWs[j.toNat]'(by omega)) = true := by rw [hlpE]; exact (hCoord jF).1
  have hlpV : f64ValRat (pb.lpWs[j.toNat]'(by omega)) = B.lamPos jF := by
    rw [hlpE]; exact (hCoord jF).2.1
  have hlnF : f64IsFinite (pb.lnWs[j.toNat]'(by omega)) = true := by
    rw [hlnE]; exact (hCoord jF).2.2.1
  have hlnV : f64ValRat (pb.lnWs[j.toNat]'(by omega)) = B.lamNeg jF := by
    rw [hlnE]; exact (hCoord jF).2.2.2.1
  have hrhoF : f64IsFinite (pb.rhoWs[j.toNat]'(by omega)) = true := by
    rw [hrhoE]; exact (hCoord jF).2.2.2.2.1
  have hrhoV : f64ValRat (pb.rhoWs[j.toNat]'(by omega)) = B.rho jF := by
    rw [hrhoE]; exact (hCoord jF).2.2.2.2.2.1
  have hlamF : f64IsFinite (lam0Ws[j.toNat]'(by omega)) = true := by
    rw [hlamE]; exact (hlamVal jF).1
  have hlamV : f64ValRat (lam0Ws[j.toNat]'(by omega)) = lam0 jF := by
    rw [hlamE]; exact (hlamVal jF).2
  have hhalfV : f64ValRat 4602678819172646912#64 = 1 / 2 := f64ValRat_half
  have hhalfF : f64IsFinite 4602678819172646912#64 = true := f64IsFinite_half
  have hbjAbs : (β jF).abs ≤ Rg.M_β := by
    have ⟨h1, h2⟩ := hBox jF; have ⟨h3, h4⟩ := Rg.hbox jF; rw [rat_abs_le_iff] at h3 h4 ⊢; grind
  have hPenExNN : 0 ≤ rangeSum 0 j.toNat (fun k : Fin P.p => B.penCoord k (β k)) :=
    finSum_nonneg fun k => by
      dsimp only
      by_cases hlt : 0 ≤ k.val ∧ k.val < j.toNat
      · simp only [hlt]
        have hpp : 0 ≤ ratPosPart (β k) := by
          unfold ratPosPart; by_cases h : 0 ≤ β k <;> simp only [h, ↓reduceIte] <;> grind
        have hnp : 0 ≤ ratNegPart (β k) := by
          unfold ratNegPart; by_cases h : β k ≤ 0 <;> simp only [h, ↓reduceIte] <;> grind
        unfold BwenProblem.penCoord
        have := Rat.mul_nonneg (Rg.hlamNN k).1 hpp
        have := Rat.mul_nonneg (Rg.hlamNN k).2 hnp
        have := Rat.mul_nonneg (rat_div_nonneg (B.hrho k) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg (β k)); grind
      · simp only [hlt, ↓reduceIte]; exact Rat.le_refl
  have hL0ExNN : 0 ≤ rangeSum 0 j.toNat (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) :=
    finSum_nonneg fun k => by
      dsimp only
      by_cases hlt : 0 ≤ k.val ∧ k.val < j.toNat
      · simp only [hlt]
        by_cases hz : β k = 0
        · simp only [hz, ↓reduceIte]; exact Rat.le_refl
        · simp only [hz, ↓reduceIte]; exact (hl0.2.2.2 k).2.2
      · simp only [hlt, ↓reduceIte]; exact Rat.le_refl
  have hCoordM := pu_pen_coord_math Rg (j := jF) hbjAbs
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  unfold CardPuCMem at hmBack
  unfold cardPuCPenSub
  sym =>
    fstep
    ftactic =>
      have hJl1 : ∀ l1W : BitVec 64,
          (f64IsFinite l1W = true ∧
            (0 < β jF → B.lamPos jF * β jF ≤ f64ValRat l1W ∧
              f64ValRat l1W ≤ B.lamPos jF * β jF + 4 * u64 * m0 + 4 * eta64) ∧
            (¬(0 < β jF) → B.lamNeg jF * (-β jF) ≤ f64ValRat l1W ∧
              f64ValRat l1W ≤ B.lamNeg jF * (-β jF) + 4 * u64 * m0 + 4 * eta64)) →
          J (l1W, ()) mI := fun l1W ⟨hl1F, hl1P, hl1N⟩ => by
        have ⟨_, hRhoPosK, hRho0K⟩ := hCoordM.2.2 (f64ValRat l1W) hl1P hl1N
        refine hJ (l1W, ()) mI ?_
        sym =>
          fsteps_nogrp; fstep
          ftactic =>
            have hJpq : ∀ pqW : BitVec 64,
                (f64IsFinite pqW = true ∧ B.penCoord jF (β jF) ≤ f64ValRat pqW ∧
                  f64ValRat pqW ≤ B.penCoord jF (β jF) + 21 * u64 * m0 +
                    (18 + (5 / 2) * Rg.M_ρ) * eta64) →
                J (pqW, ()) mI := fun pqW ⟨hpqF, hpq1, hpq2⟩ => by
              have ⟨hPen950, hL0950, hAddK⟩ := pu_pen_acc_math Rg hPpMax hKp hMl0NN hMl0200 hcLt
                (j := jF) hbjAbs (hl0.2.2.2 jF).2.2 (hMl0Bd jF) hPenExNN hpenExUb hL0ExNN hl0ExUb
                hpenLo hpenHi hl0Lo hl0Hi hpq1 hpq2
              refine hJ (pqW, ()) mI ?_
              sym =>
                ftactic =>
                  refine head_wp_call (vs := (penHi, pqW, ())) rfl
                    (hAddHi (penHi, pqW, ()) mI _ X
                      ⟨hpenF, hpqF, hPen950, fun penN hpenNF hpn1 hpn2 => ?_⟩)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call (vs := (l0Hi, lam0Ws[j.toNat]'(by omega), ())) rfl
                        (hAddHi (l0Hi, lam0Ws[j.toNat]'(by omega), ()) mI _ X
                          ⟨hl0F, hlamF, by rw [hlamV]; exact hL0950,
                            fun l0N hl0NF hln1 hln2 => ?_⟩)
                      rw [hlamV] at hln1 hln2
                      have ⟨hP1, hP2, hL1, hL2⟩ := hAddK (f64ValRat penN) (f64ValRat l0N)
                        hpn1 hpn2 hln1 hln2
                      have hPFM : (penN &&& 9218868437227405312#64) ≠ 9218868437227405312#64 :=
                        (f64IsFinite_iff_expMask _).mp hpenNF
                      have hLFM : (l0N &&& 9218868437227405312#64) ≠ 9218868437227405312#64 :=
                        (f64IsFinite_iff_expMask _).mp hl0NF
                      sym =>
                        fstep
                        ftactic =>
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              refine ⟨hpenNF, hl0NF, ?_, ?_, ?_, ?_⟩
                              · rw [rangeSum_step (Nat.zero_le _) hjLt]; exact hP1
                              · rw [rangeSum_step (Nat.zero_le _) hjLt]; exact hP2
                              · rw [rangeSum_step (Nat.zero_le _) hjLt]
                                change _ ≤ f64ValRat l0N
                                rw [ite_eq_right hbjNe0]; exact hL1
                              · rw [rangeSum_step (Nat.zero_le _) hjLt]
                                change f64ValRat l0N ≤ _
                                rw [ite_eq_right hbjNe0]; exact hL2
            clear hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hrhoPos : 0 < B.rho jF := by
                    rw [← hrhoV]; exact (fcmpLeaf_gt_zero_iff hrhoF).mp (by assumption)
                  have ⟨hbb950, hB2K⟩ := hRhoPosK hrhoPos
                  refine head_wp_call (vs := (bjW, bjW, ())) rfl
                    (hMulHi (bjW, bjW, ()) mI _ X
                      ⟨hbjF, hbjF, by rw [hbjV]; exact hbb950, fun b2W hb2F hb21 hb22 => ?_⟩)
                  rw [hbjV] at hb21 hb22
                  have ⟨hrb950, hRBK⟩ := hB2K (f64ValRat b2W) hb21 hb22
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call (vs := (pb.rhoWs[j.toNat]'(by omega), b2W, ())) rfl
                        (hMulHi (pb.rhoWs[j.toNat]'(by omega), b2W, ()) mI _ X
                          ⟨hrhoF, hb2F, by rw [hrhoV]; exact hrb950,
                            fun rb2W hrb2F hrb1 hrb2 => ?_⟩)
                      rw [hrhoV] at hrb1 hrb2
                      have ⟨hq950, hQK⟩ := hRBK (f64ValRat rb2W) hrb1 hrb2
                      refine head_wp_call (vs := (4602678819172646912#64, rb2W, ())) rfl
                        (hMulHi (4602678819172646912#64, rb2W, ()) mI _ X
                          ⟨hhalfF, hrb2F, by rw [hhalfV]; exact hq950, fun qW hqF hq1 hq2 => ?_⟩)
                      rw [hhalfV] at hq1 hq2
                      have ⟨hlq950, hPQK⟩ := hQK (f64ValRat qW) hq1 hq2
                      refine head_wp_call (vs := (l1W, qW, ())) rfl
                        (hAddHi (l1W, qW, ()) mI _ X
                          ⟨hl1F, hqF, hlq950, fun pqW hpqF hpq1 hpq2 => ?_⟩)
                      have ⟨h1, h2⟩ := hPQK (f64ValRat pqW) hpq1 hpq2
                      exact hJpq pqW ⟨hpqF, h1, h2⟩
              · tactic =>
                  have hrho0 : B.rho jF = 0 := by
                    have hnn := B.hrho jF
                    by_cases h0 : B.rho jF = 0
                    · exact h0
                    · exfalso
                      have h1 := (fcmpLeaf_gt_zero_iff hrhoF).mpr (by rw [hrhoV]; grind)
                      have h2 : fcmpLeaf .gt .d (pb.rhoWs[j.toNat]'(by omega)) 0#64 = false :=
                        by assumption
                      rw [h1] at h2; cases h2
                  have ⟨h1, h2⟩ := hRho0K hrho0
                  exact ⟨hl1F, h1, h2⟩
      clear hJ
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hpos : 0 < β jF := by
              dsimp only [β, jF]; rw [← hbjV]; exact (fcmpLeaf_gt_zero_iff hbjF).mp (by assumption)
            have ⟨h950, hleM⟩ := hCoordM.1 hpos
            refine head_wp_call (vs := (pb.lpWs[j.toNat]'(by omega), bjW, ())) rfl
              (hMulHi (pb.lpWs[j.toNat]'(by omega), bjW, ()) mI _ X
                ⟨hlpF, hbjF, by rw [hlpV, hbjV]; exact h950, fun l1W hl1F hl11 hl12 => ?_⟩)
            rw [hlpV, hbjV] at hl11 hl12
            have hm := Rat.mul_le_mul_of_nonneg_left hleM (by have := u64_pos; grind : 0 ≤ 4 * u64)
            exact hJl1 l1W ⟨hl1F, fun _ => ⟨hl11, by grind⟩, fun h => absurd hpos h⟩
        · ftactic =>
            have hnpos : ¬(0 < β jF) := fun h => by
              have h1 := (fcmpLeaf_gt_zero_iff hbjF).mpr (by rwa [hbjV])
              have h2 : fcmpLeaf .gt .d bjW 0#64 = false := by assumption
              rw [h1] at h2; cases h2
            have ⟨h950, hleM⟩ := hCoordM.2.1 hnpos
            have hnbF : f64IsFinite (bjW ^^^ 0x8000000000000000#64) = true := by
              rw [f64IsFinite_fneg]; exact hbjF
            refine head_wp_call (vs := (pb.lnWs[j.toNat]'(by omega),
                bjW ^^^ 0x8000000000000000#64, ())) rfl
              (hMulHi (pb.lnWs[j.toNat]'(by omega), bjW ^^^ 0x8000000000000000#64, ()) mI _ X
                ⟨hlnF, hnbF, by rw [hlnV, f64ValRat_neg, hbjV]; exact h950,
                  fun l1W hl1F hl11 hl12 => ?_⟩)
            rw [hlnV, f64ValRat_neg, hbjV] at hl11 hl12
            have hm := Rat.mul_le_mul_of_nonneg_left hleM (by have := u64_pos; grind : 0 ≤ 4 * u64)
            exact hJl1 l1W ⟨hl1F, fun h => absurd h hnpos, fun _ => ⟨hl11, by grind⟩⟩

private theorem card_pu_col_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr nBV rHiPtr j penHi l0Hi bjW xjPtr : BitVec 64}
    {Jcol : Cont [i64, f64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat} {K c : Nat}
    {lam0Ws betaWs rLo rHi : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hnBV : nBV = ps.n) (hrHiDef : rHiPtr = work2nPtr + ps.n * 8#64)
    (hxjDef : xjPtr = ps.pX + j * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hcLt : c < K) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ k : Fin P.p, lam0 k ≤ M_lam0)
    (hlamLen : lam0Ws.length = P.p) (hrLoL : rLo.length = P.n) (hrHiL : rHi.length = P.n)
    (hjLt : j.toNat < P.p)
    (hlamVal : ∀ k : Fin P.p,
      f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧ f64ValRat (lam0Ws.getD k.val 0#64) = lam0 k)
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hCard : supportCount (fun k : Fin P.p => f64ValRat (betaWs.getD k.val 0#64)) ≤ K)
    (hbjF : f64IsFinite bjW = true)
    (hbjV : f64ValRat bjW = f64ValRat (betaWs.getD j.toNat 0#64))
    (hbjNe0 : f64ValRat (betaWs.getD j.toNat 0#64) ≠ 0)
    (hpenF : f64IsFinite penHi = true) (hl0F : f64IsFinite l0Hi = true)
    (hpenExUb : rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ (c : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExUb : rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ (c : Rat) * M_lam0)
    (hpenLo : rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penHi)
    (hpenHi : f64ValRat penHi ≤ rangeSum 0 j.toNat (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) + (c : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi)
    (hl0Hi : f64ValRat l0Hi ≤ rangeSum 0 j.toNat (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) + (c : Rat) *
          puL0Step K M_lam0)
    (hRes : ∀ i : Fin P.n,
      let rEx := P.y i - rangeSum 0 j.toNat (fun k => P.X i k * f64ValRat (betaWs.getD k.val 0#64))
      f64IsFinite (rLo.getD i.val 0#64) = true ∧ f64IsFinite (rHi.getD i.val 0#64) = true ∧
      rEx - (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ f64ValRat (rLo.getD i.val 0#64) ∧
      f64ValRat (rLo.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHi.getD i.val 0#64) ∧
      f64ValRat (rHi.getD i.val 0#64) ≤ rEx + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)
    (hmL : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo rHi
      out0 R mL)
    (hNext : ∀ (iN penN l0N : BitVec 64) (rLoN rHiN : List (BitVec 64)) (mN : Mem 64),
      f64IsFinite penN = true → f64IsFinite l0N = true →
      rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penN →
      f64ValRat penN ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).penCoord k
          (f64ValRat (betaWs.getD k.val 0#64))) +
        ((c + 1 : Nat) : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ →
      rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0N →
      f64ValRat l0N ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) +
        ((c + 1 : Nat) : Rat) * puL0Step K M_lam0 →
      rLoN.length = P.n → rHiN.length = P.n →
      (∀ i : Fin P.n,
        let rEx := P.y i - rangeSum 0 (j.toNat + 1)
          (fun k => P.X i k * f64ValRat (betaWs.getD k.val 0#64))
        f64IsFinite (rLoN.getD i.val 0#64) = true ∧ f64IsFinite (rHiN.getD i.val 0#64) = true ∧
        rEx - ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
          f64ValRat (rLoN.getD i.val 0#64) ∧
        f64ValRat (rLoN.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHiN.getD i.val 0#64) ∧
        f64ValRat (rHiN.getD i.val 0#64) ≤
          rEx + ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) →
      CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoN rHiN
        out0 R mN →
      Jcol (iN, penN, l0N, ()) mN) :
    wp Γ Q X (cardPuCColSub probPtr lam0Ptr work2nPtr outPtr nBV rHiPtr j penHi l0Hi bjW
      (Jcol, ()) xjPtr) mL := by
  subst hnBV hrHiDef hxjDef
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbjAbs : (β jF).abs ≤ Rg.M_β := by
    have ⟨h1, h2⟩ := hBox jF; have ⟨h3, h4⟩ := Rg.hbox jF; rw [rat_abs_le_iff] at h3 h4 ⊢; grind
  have hColSp := puC_col_split (pX := ps.pX) hXLen hjLt hPn hPnMax hPpMax
  have hColLen : ((pb.xWs.drop (j.toNat * P.n)).take P.n).length = P.n := col_take_len hXLen hjLt
  let xjWs := (pb.xWs.drop (j.toNat * P.n)).take P.n
  let Rrest : Mem 64 → Prop :=
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
      array64 (ps.pX + j * ps.n * 8#64 + BitVec.ofNat 64 (8 * P.n))
        ((pb.xWs.drop (j.toNat * P.n)).drop P.n) ⋆
      array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
        out0.certified, out0.screenedCount, out0.errCode] ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      ((if ps.nGroups = 0#64 then emp
        else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
             array (t := i32) ps.pGroupKind pb.gKindWs ⋆
             array64 ps.pGroupW pb.gWws) ⋆ R)
  have hmSplit : (array64 (ps.pX + j * ps.n * 8#64) xjWs ⋆ array64 work2nPtr rLo ⋆
      array64 (work2nPtr + ps.n * 8#64) rHi ⋆ Rrest) mL := by
    unfold CardPuCMem at hmL; rw [hColSp] at hmL
    dsimp only [xjWs, Rrest]; exact sep_cast hmL (by sep_perm)
  clear hmL
  unfold cardPuCColSub
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) mI =>
      i.toNat ≤ P.n ∧ ∃ rL1 rH1 : List (BitVec 64), rL1.length = P.n ∧ rH1.length = P.n ∧
      (∀ k : Fin P.n,
        let rEx := P.y k - rangeSum 0 (if k.val < i.toNat then j.toNat + 1 else j.toNat)
          (fun q => P.X k q * β q)
        let cnt := if k.val < i.toNat then c + 1 else c
        f64IsFinite (rL1.getD k.val 0#64) = true ∧ f64IsFinite (rH1.getD k.val 0#64) = true ∧
        rEx - (cnt : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ f64ValRat (rL1.getD k.val 0#64) ∧
        f64ValRat (rL1.getD k.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rH1.getD k.val 0#64) ∧
        f64ValRat (rH1.getD k.val 0#64) ≤ rEx + (cnt : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) ∧
      (array64 (ps.pX + j * ps.n * 8#64) xjWs ⋆ array64 work2nPtr rL1 ⋆
        array64 (work2nPtr + ps.n * 8#64) rH1 ⋆ Rrest) mI)
    (fun (i, ()) _ => P.n - i.toNat)
    (fun Jt hJt => by
      sym => fsteps; tactic =>
        exact ⟨Nat.zero_le _, rLo, rHi, hrLoL, hrHiL,
          fun k => by simp only [show ((0 : BitVec 64)).toNat = 0 from rfl, Nat.not_lt_zero,
            ↓reduceIte]; exact hRes k, hmSplit⟩)
    (fun Jt (i, ()) mI ⟨hiLe, rL1, rH1, hrL1, hrH1, hResI, hmI⟩ ihT => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hiLt : i.toNat < P.n := by omega
        have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
        let iF : Fin P.n := ⟨i.toNat, hiLt⟩
        have hxjLen : xjWs.length = P.n := by
          dsimp only [xjWs]; simp only [List.length_take, List.length_drop, hXLen]
          have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
          rw [Nat.succ_mul] at h1; rw [Nat.mul_comm P.n P.p]; omega
        have hxiE : xjWs[i.toNat]'(by omega) = pb.xWs.getD (j.toNat * P.n + i.toNat) 0#64 := by
          rw [getElem_eq_getD xjWs 0#64 (by omega) rfl]
          simp only [xjWs, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
            hiLt, ↓reduceIte]
        have hxiF : f64IsFinite (xjWs[i.toNat]'(by omega)) = true := by
          rw [hxiE]; exact (hXVal iF jF).1
        have hxiV : f64ValRat (xjWs[i.toNat]'(by omega)) = B.X iF jF := by
          rw [hxiE]; exact (hXVal iF jF).2
        have hrlE := getElem_eq_getD rL1 0#64 (show i.toNat < rL1.length by omega) rfl
        have hrhE := getElem_eq_getD rH1 0#64 (show i.toNat < rH1.length by omega) rfl
        have hRi := hResI iF
        have hnotLt : ¬(iF.val < i.toNat) := Nat.lt_irrefl i.toNat
        simp only [hnotLt, ↓reduceIte] at hRi
        obtain ⟨hrlF, hrhF, hrl1, hrl2, hrh1, hrh2⟩ := hRi
        have hrExNext : (P.y iF - rangeSum 0 j.toNat (fun q => P.X iF q * β q) -
            B.X iF jF * β jF).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β := by
          have hst := rangeSum_step (p := P.p) (f := fun q => P.X iF q * β q) (Nat.zero_le _) hjLt
          have hb := pu_partial_res_abs_le Rg hBox hCard iF (j.toNat + 1)
          change (P.y iF - rangeSum 0 (j.toNat + 1) (fun q => P.X iF q * β q)).abs ≤ _ at hb
          rw [hst] at hb
          have heq : P.y iF - (rangeSum 0 j.toNat (fun q => P.X iF q * β q) + P.X iF jF * β jF) =
              P.y iF - rangeSum 0 j.toNat (fun q => P.X iF q * β q) - B.X iF jF * β jF := by
            change _ = P.y iF - rangeSum 0 j.toNat (fun q => P.X iF q * β q) - P.X iF jF * β jF
            grind
          rwa [← heq]
        have hColM := fun (pLo pHi rLoN rHiN : Rat) =>
          pu_col_step_math Rg hPpMax hKp hcLt hrExNext (Rg.hX iF jF) hbjAbs
            hrl1 hrl2 hrh1 hrh2 (pLo := pLo) (pHi := pHi) (rLoN := rLoN) (rHiN := rHiN)
        have hxb950 := (hColM 0 0 0 0).1
        refine head_wp_call (vs := (xjWs[i.toNat]'(by omega), bjW, ())) rfl
          (hMulLo (xjWs[i.toNat]'(by omega), bjW, ()) mI _ X
            ⟨hxiF, hbjF, by rw [hxiV, hbjV]; exact hxb950, fun pLoW hpLoF hpL1 hpL2 => ?_⟩)
        rw [hxiV, hbjV] at hpL1 hpL2
        refine head_wp_call (vs := (xjWs[i.toNat]'(by omega), bjW, ())) rfl
          (hMulHi (xjWs[i.toNat]'(by omega), bjW, ()) mI _ X
            ⟨hxiF, hbjF, by rw [hxiV, hbjV]; exact hxb950, fun pHiW hpHiF hpH1 hpH2 => ?_⟩)
        rw [hxiV, hbjV] at hpH1 hpH2
        have hL950 := ((hColM (f64ValRat pLoW) (f64ValRat pHiW) 0 0).2 hpL1 hpL2 hpH1 hpH2).1
        have hH950 := ((hColM (f64ValRat pLoW) (f64ValRat pHiW) 0 0).2 hpL1 hpL2 hpH1 hpH2).2.1
        have hSubK := fun (nl nh : Rat) =>
          ((hColM (f64ValRat pLoW) (f64ValRat pHiW) nl nh).2 hpL1 hpL2 hpH1 hpH2).2.2
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call (vs := (rL1[i.toNat]'(by omega), pHiW, ())) rfl
              (hSubLo (rL1[i.toNat]'(by omega), pHiW, ()) mI _ X
                ⟨hrlE ▸ hrlF, hpHiF, by rw [hrlE]; exact hL950, fun nlW hnlF hnl1 hnl2 => ?_⟩)
            rw [hrlE] at hnl1 hnl2
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs := (rH1[i.toNat]'(by omega), pLoW, ())) rfl
                  (hSubHi (rH1[i.toNat]'(by omega), pLoW, ()) mI _ X
                    ⟨hrhE ▸ hrhF, hpLoF, by rw [hrhE]; exact hH950, fun nhW hnhF hnh1 hnh2 => ?_⟩)
                rw [hrhE] at hnh1 hnh2
                have ⟨hN1, hN2, hN3, hN4⟩ :=
                  hSubK (f64ValRat nlW) (f64ValRat nhW) hnl1 hnl2 hnh1 hnh2
                have hnlM : (nlW &&& 9218868437227405312#64) ≠ 9218868437227405312#64 :=
                  (f64IsFinite_iff_expMask _).mp hnlF
                have hnhM : (nhW &&& 9218868437227405312#64) ≠ 9218868437227405312#64 :=
                  (f64IsFinite_iff_expMask _).mp hnhF
                sym =>
                  fstep
                  ftactic =>
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hi1]; omega
                      · tactic =>
                          refine ⟨by rw [hi1]; omega, rL1.set i.toNat nlW, rH1.set i.toNat nhW,
                            by simp [hrL1], by simp [hrH1], fun k => ?_, by framecalc⟩
                          rw [puC_list_set_getD rL1 0#64 i.toNat k.val nlW (by omega),
                            puC_list_set_getD rH1 0#64 i.toNat k.val nhW (by omega), hi1]
                          by_cases hki : k.val = i.toNat
                          · have hkEq : k = iF := Fin.ext hki; subst hkEq
                            simp only [hki, ↓reduceIte, Nat.lt_succ_self]
                            rw [rangeSum_step (Nat.zero_le _) hjLt]
                            have hrStep : P.y iF - (rangeSum 0 j.toNat (fun q => P.X iF q * β q) +
                                P.X iF jF * β jF) =
                                P.y iF - rangeSum 0 j.toNat (fun q => P.X iF q * β q) -
                                B.X iF jF * β jF := by
                              change _ = P.y iF - rangeSum 0 j.toNat (fun q => P.X iF q * β q) -
                                P.X iF jF * β jF
                              grind
                            rw [hrStep]; exact ⟨hnlF, hnhF, hN1, hN2, hN3, hN4⟩
                          · simp only [hki, ↓reduceIte]
                            have hltIff : (k.val < i.toNat + 1) ↔ (k.val < i.toNat) := by omega
                            simp only [hltIff]; exact hResI k
    · ftactic =>
        have hiEq : i.toNat = P.n := by omega
        have hResDone : ∀ k : Fin P.n,
            let rEx := P.y k - rangeSum 0 (j.toNat + 1) (fun q => P.X k q * β q)
            f64IsFinite (rL1.getD k.val 0#64) = true ∧ f64IsFinite (rH1.getD k.val 0#64) = true ∧
            rEx - ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
              f64ValRat (rL1.getD k.val 0#64) ∧
            f64ValRat (rL1.getD k.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rH1.getD k.val 0#64) ∧
            f64ValRat (rH1.getD k.val 0#64) ≤
              rEx + ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β := fun k => by
          have hk := hResI k; simp only [hiEq, k.isLt, ↓reduceIte] at hk; exact hk
        have hmBack : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs
            rL1 rH1 out0 R mI := by
          unfold CardPuCMem; rw [hColSp]; dsimp only [xjWs, Rrest] at hmI
          exact sep_cast hmI (by sep_perm)
        exact card_pu_pen_comp_wp hAddHi hMulHi hVal hl0 hKp hcLt hMl0NN hMl0200 hMl0Bd hlamLen
          hjLt hlamVal hBox hbjF hbjV hbjNe0 hpenF hl0F hpenExUb hl0ExUb hpenLo hpenHi hl0Lo hl0Hi
          hmBack (fun penN l0N ⟨h1, h2, h3, h4, h5, h6⟩ =>
            hNext i penN l0N rL1 rH1 mI h1 h2 h3 h4 h5 h6 hrL1 hrH1 hResDone hmBack)

private theorem card_pu_main_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr nBV pBV rHiPtr i0 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat} {K : Nat}
    {lam0Ws betaWs rLo0 rHi0 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p) (hrHiDef : rHiPtr = work2nPtr + ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ k : Fin P.p, lam0 k ≤ M_lam0)
    (hlamLen : lam0Ws.length = P.p) (hbetaLen : betaWs.length = P.p)
    (hrLoL : rLo0.length = P.n) (hrHiL : rHi0.length = P.n)
    (hlamVal : ∀ k : Fin P.p,
      f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧ f64ValRat (lam0Ws.getD k.val 0#64) = lam0 k)
    (hBetaFin : ∀ k : Fin P.p, f64IsFinite (betaWs.getD k.val 0#64) = true)
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun k => f64ValRat (betaWs.getD k.val 0#64)))
    (hCard : supportCount (fun k : Fin P.p => f64ValRat (betaWs.getD k.val 0#64)) ≤ K)
    (hInitY : ∀ i : Fin P.n,
      rLo0.getD i.val 0#64 = pb.yWs.getD i.val 0#64 ∧ rHi0.getD i.val 0#64 = pb.yWs.getD i.val 0#64)
    (hm0 : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo0 rHi0
      out0 R m0)
    (hQ : ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      f64IsFinite out'.P_hi = true → P.BoxFeas β →
      unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi →
      f64ValRat out'.P_hi ≤ pow2Z 890 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β +
        l0LeafPrimalFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β + l0CardPrimalFpErr Rg M_lam0 →
      Q (true, ()) m') :
    wp Γ Q X (cardPuCMainSub probPtr lam0Ptr betaPtr work2nPtr outPtr nBV pBV rHiPtr i0) m0 := by
  subst hnBV hpBV hrHiDef
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hYVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
  let nzCount : Nat → Nat :=
    fun jN => finCount (fun k : Fin P.p => decide (k.val < jN) && decide (β k ≠ 0))
  have hCard' : supportCount β ≤ K := hCard
  have hnzLeK : ∀ jN, nzCount jN ≤ K := fun jN => by
    have h1 : nzCount jN ≤ supportCount β := by
      unfold nzCount supportCount
      refine finCount_le fun k hk => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; simp [hk.2]
    omega
  have hpenExUb_of_nz : ∀ jN, rangeSum 0 jN (fun k : Fin P.p => B.penCoord k (β k)) ≤
      (nzCount jN : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ := fun jN => by
    have h1 : rangeSum 0 jN (fun k : Fin P.p => B.penCoord k (β k)) ≤
        finSum (fun k : Fin P.p =>
          if decide (k.val < jN) && decide (β k ≠ 0) then puPen0 Rg.M_β Rg.M_lam Rg.M_ρ else 0) :=
            by
      unfold rangeSum; refine finSum_le fun k => ?_
      by_cases hlt : k.val < jN
      · by_cases hz : β k = 0
        · have hdec : decide (β k ≠ 0) = false := decide_eq_false (fun h => h hz)
          simp only [hlt, Nat.zero_le, and_self, hdec, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
          rw [hz, bwen_penCoord_zero]; exact Rat.le_refl
        · have hdec : decide (β k ≠ 0) = true := decide_eq_true hz
          simp only [hlt, Nat.zero_le, and_self, decide_true, hdec, Bool.and_self, ↓reduceIte]
          have hbjAbs : (β k).abs ≤ Rg.M_β := by
            have ⟨h1, h2⟩ := hBox k; have ⟨h3, h4⟩ := Rg.hbox k; rw [rat_abs_le_iff] at h3 h4 ⊢
            grind
          unfold BwenProblem.penCoord ratPosPart ratNegPart puPen0
          have hl1 : B.lamPos k * (if 0 ≤ β k then β k else 0) +
              B.lamNeg k * (if β k ≤ 0 then -β k else 0) ≤ Rg.M_lam * Rg.M_β := by
            have hab := rat_abs_le_iff.mp hbjAbs
            by_cases hp : 0 ≤ β k
            · by_cases hn : β k ≤ 0
              · exact absurd (by grind) hz
              · simp only [hp, hn, ↓reduceIte]
                have := rat_mul_le_mul (Rg.hlamNN k).1 hp (Rg.hlam k).1 hab.2; grind
            · have hn : β k ≤ 0 := by grind
              simp only [hp, hn, ↓reduceIte]
              have hnegNN : 0 ≤ -β k := by grind
              have hnegLe : -β k ≤ Rg.M_β := by grind
              have := rat_mul_le_mul (Rg.hlamNN k).2 hnegNN (Rg.hlam k).2 hnegLe; grind
          have hsq := rat_sq_le_sq_of_abs_le (a := β k) (b := Rg.M_β)
            (by rw [rat_abs_eq Rg.M_β]; simp only [Rg.hMβ, ↓reduceIte]; exact hbjAbs)
          have hr := rat_mul_le_mul (B.hrho k) (ratSq_nonneg _) (Rg.hrhoHi k) hsq
          grind
      · simp [hlt]
    rw [finSum_ite_bool_const] at h1; exact h1
  have hl0ExUb_of_nz : ∀ jN, rangeSum 0 jN (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
      (nzCount jN : Rat) * M_lam0 := fun jN => by
    have h1 : rangeSum 0 jN (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
        finSum (fun k : Fin P.p =>
          if decide (k.val < jN) && decide (β k ≠ 0) then M_lam0 else 0) := by
      unfold rangeSum; refine finSum_le fun k => ?_
      by_cases hlt : k.val < jN
      · by_cases hz : β k = 0
        · simp [hlt, hz]
        · have hdec : decide (β k ≠ 0) = true := decide_eq_true hz
          simp only [hlt, Nat.zero_le, and_self, hz, decide_true, hdec, Bool.and_self, ↓reduceIte]
          exact hMl0Bd k
      · simp [hlt]
    rw [finSum_ite_bool_const] at h1; exact h1
  unfold cardPuCMainSub
  refine wp_loop_inv (ts := [i64, i64, f64, f64])
    (fun (j, _, penHi, l0Hi, ()) mL =>
      j.toNat ≤ P.p ∧ f64IsFinite penHi = true ∧ f64IsFinite l0Hi = true ∧
      (f64ValRat penHi ≠ 0 → 1 ≤ nzCount j.toNat) ∧
      rangeSum 0 j.toNat (fun k : Fin P.p => B.penCoord k (β k)) ≤ f64ValRat penHi ∧
      f64ValRat penHi ≤ rangeSum 0 j.toNat (fun k : Fin P.p => B.penCoord k (β k)) +
        (nzCount j.toNat : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ ∧
      rangeSum 0 j.toNat (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi ∧
      f64ValRat l0Hi ≤ rangeSum 0 j.toNat (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) +
        (nzCount j.toNat : Rat) * puL0Step K M_lam0 ∧
      ∃ rLo rHi : List (BitVec 64), rLo.length = P.n ∧ rHi.length = P.n ∧
        (∀ i : Fin P.n,
          let rEx := P.y i - rangeSum 0 j.toNat (fun k => P.X i k * β k)
          f64IsFinite (rLo.getD i.val 0#64) = true ∧ f64IsFinite (rHi.getD i.val 0#64) = true ∧
          rEx - (nzCount j.toNat : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
            f64ValRat (rLo.getD i.val 0#64) ∧
          f64ValRat (rLo.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHi.getD i.val 0#64) ∧
          f64ValRat (rHi.getD i.val 0#64) ≤
            rEx + (nzCount j.toNat : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) ∧
        CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo rHi out0 R mL)
    (fun (j, _, _, _, ()) _ => P.p - j.toNat)
    (fun Jt hJt => by
      sym => fsteps; tactic =>
        have hnz0 : nzCount 0 = 0 := finCount_range_zero _
        refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero, fun h => absurd hz0 h,
          ?_, ?_, ?_, ?_, rLo0, rHi0, hrLoL, hrHiL, fun i => ?_, hm0⟩
        · rw [hz0, show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq]; exact Rat.le_refl
        · rw [hz0, show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq, hnz0]; grind
        · rw [hz0, show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq]; exact Rat.le_refl
        · rw [hz0, show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq, hnz0]; grind
        · rw [show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero_eq, hnz0, (hInitY i).1,
            (hInitY i).2,
            (hYVal i).2]
          exact ⟨(hYVal i).1, (hYVal i).1, by grind, by grind, by grind, by grind⟩)
    (fun Jt (j, iCur, penHi, l0Hi, ()) mL
      ⟨hjLe, hpenF, hl0F, hpenNZ, hpenLo, hpenHi, hl0Lo, hl0Hi, rLo, rHi, hrLoL, hrHiL,
        hRes, hmL⟩ ihT => ?_)
  unfold CardPuCMem at hmL
  sym =>
    fsteps_nogrp
    · fstep
      ftactic =>
        have hjLt : j.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
        let jF : Fin P.p := ⟨j.toNat, hjLt⟩
        have hbjE := getElem_eq_getD betaWs 0#64 (show j.toNat < betaWs.length by omega) rfl
        have hbjF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := hbjE ▸ hBetaFin jF
        have hbjV : f64ValRat (betaWs[j.toNat]'(by omega)) = β jF := by rw [hbjE]
        have hnzStep := finCount_range_step (p := P.p) (fun k : Fin P.p => decide (β k ≠ 0)) hjLt
        have hJstep : ∀ (iN penN l0N : BitVec 64) (rLoN rHiN : List (BitVec 64)) (mN : Mem 64),
            (f64IsFinite penN = true ∧ f64IsFinite l0N = true ∧
             (f64ValRat penN ≠ 0 → 1 ≤ nzCount (j.toNat + 1)) ∧
             rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => B.penCoord k (β k)) ≤ f64ValRat penN ∧
             f64ValRat penN ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => B.penCoord k (β k)) +
               (nzCount (j.toNat + 1) : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ ∧
             rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
               f64ValRat l0N ∧
             f64ValRat l0N ≤ rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => if β k =
               0 then 0 else lam0 k) +
               (nzCount (j.toNat + 1) : Rat) * puL0Step K M_lam0 ∧
             rLoN.length = P.n ∧ rHiN.length = P.n ∧
             (∀ i : Fin P.n,
               let rEx := P.y i - rangeSum 0 (j.toNat + 1) (fun k => P.X i k * β k)
               f64IsFinite (rLoN.getD i.val 0#64) = true ∧ f64IsFinite (rHiN.getD i.val 0#64) =
                 true ∧
               rEx - (nzCount (j.toNat + 1) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
                 f64ValRat (rLoN.getD i.val 0#64) ∧
               f64ValRat (rLoN.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHiN.getD i.val 0#64) ∧
               f64ValRat (rHiN.getD i.val 0#64) ≤
                 rEx + (nzCount (j.toNat + 1) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) ∧
             CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoN rHiN
               out0 R mN) →
            J (iN, penN, l0N, ()) mN := fun iN penN l0N rLoN rHiN mN
              ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, hmN⟩ => by
          refine hJ (iN, penN, l0N, ()) mN ?_
          sym =>
            fsteps_nogrp
            · tactic => rw [hj1]; omega
            · tactic =>
                rw [hj1]
                exact ⟨by omega, h1, h2, h3, h5, h6, h7, h8, rLoN, rHiN, h9, h10, h11, hmN⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbjNe0 : β jF ≠ 0 := by
                rw [← hbjV]; exact (fcmpLeaf_ne_zero_iff hbjF).mp (by assumption)
              have hnzInc : nzCount (j.toNat + 1) = nzCount j.toNat + 1 := by
                dsimp only [nzCount]; rw [hnzStep, decide_eq_true hbjNe0]; simp only [↓reduceIte]
              have hcLt : nzCount j.toNat < K := by have := hnzLeK (j.toNat + 1); omega
              exact card_pu_col_comp_wp hAddHi hSubLo hSubHi hMulLo hMulHi rfl rfl rfl
                hVal hl0 hKp hcLt hMl0NN hMl0200 hMl0Bd hlamLen hrLoL hrHiL hjLt hlamVal hBox
                hCard hbjF hbjV hbjNe0 hpenF hl0F (hpenExUb_of_nz j.toNat) (hl0ExUb_of_nz j.toNat)
                hpenLo hpenHi hl0Lo hl0Hi hRes hmL
                (fun iN penN l0N rLoN rHiN mN h1 h2 h3 h4 h5 h6 h7 h8 h9 hmN =>
                  hJstep iN penN l0N rLoN rHiN mN
                    ⟨h1, h2, fun _ => by omega, h3, by rw [hnzInc]; exact h4,
                      h5, by rw [hnzInc]; exact h6, h7, h8, by rw [hnzInc]; exact h9, hmN⟩)
          · tactic =>
              have hbj0 : β jF = 0 := by rw [← hbjV]; exact val_zero_of_not_ne hbjF (by assumption)
              have hnzEq : nzCount (j.toNat + 1) = nzCount j.toNat := by
                dsimp only [nzCount]; rw [hnzStep, decide_eq_false (fun h => h hbj0)]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have hpen0 : B.penCoord jF (β jF) = 0 := by rw [hbj0]; exact bwen_penCoord_zero B jF
              exact hJstep iCur penHi l0Hi rLo rHi mL
                ⟨hpenF, hl0F, fun h => by rw [hnzEq]; exact hpenNZ h,
                  by rw [rangeSum_step (Nat.zero_le _) hjLt, hpen0]; grind,
                  by rw [rangeSum_step (Nat.zero_le _) hjLt, hpen0, hnzEq]; grind,
                  by rw [rangeSum_step (Nat.zero_le _) hjLt]; change _ ≤ f64ValRat l0Hi
                     rw [ite_eq_left hbj0]; grind,
                  by rw [rangeSum_step (Nat.zero_le _) hjLt, hnzEq]; change f64ValRat l0Hi ≤ _
                     rw [ite_eq_left hbj0]; grind,
                  hrLoL, hrHiL, fun i => by
                    rw [rangeSum_step (Nat.zero_le _) hjLt, hnzEq, hbj0]
                    have hm0 : P.X i jF * 0 = 0 := by grind
                    rw [hm0]; simpa [Rat.add_zero] using hRes i, hmL⟩
    · ftactic =>
        have hjEq : j.toNat = P.p := by omega
        have hnzK : nzCount P.p ≤ K := hnzLeK P.p
        have hnzKR : (nzCount P.p : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hnzK
        have hm0NN := (pu_pen0_bounds Rg).1
        have hpenStepNN : 0 ≤ puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ := by
          unfold puPenStep
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 24 * u64) hm0NN
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 5 * u64)
            (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hm0NN)
          have :=
            Rat.mul_nonneg (by have := Rg.hMρ; grind : 0 ≤ 24 + 3 * Rg.M_ρ) (Rat.le_of_lt eta64_pos)
          grind
        have hl0StepNN : 0 ≤ puL0Step K M_lam0 := by
          unfold puL0Step
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 5 * u64)
            (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hMl0NN)
          have := eta64_pos; grind
        have hdrStepNN : 0 ≤ puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β := by
          unfold puDeltaRStep
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 10 * u64)
            (pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ)
          have := eta64_pos; grind
        rw [hjEq, rangeSum_full_eq] at hpenLo hpenHi hl0Lo hl0Hi
        have hpenExK : finSum (fun k : Fin P.p => B.penCoord k (β k)) ≤
            (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ := by
          have h1 := hpenExUb_of_nz P.p; rw [rangeSum_full_eq] at h1
          have h2 := Rat.mul_le_mul_of_nonneg_right hnzKR hm0NN; grind
        have hl0ExK : finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
            (K : Rat) * M_lam0 := by
          have h1 := hl0ExUb_of_nz P.p; rw [rangeSum_full_eq] at h1
          have h2 := Rat.mul_le_mul_of_nonneg_right hnzKR hMl0NN; grind
        have hpenHiK : f64ValRat penHi ≤ finSum (fun k : Fin P.p => B.penCoord k (β k)) +
            (K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ := by
          have := Rat.mul_le_mul_of_nonneg_right hnzKR hpenStepNN; grind
        have hl0HiK : f64ValRat l0Hi ≤ finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) +
            (K : Rat) * puL0Step K M_lam0 := by
          have := Rat.mul_le_mul_of_nonneg_right hnzKR hl0StepNN; grind
        have hResK : ∀ i : Fin P.n,
            let rEx := B.res β i
            f64IsFinite (rLo.getD i.val 0#64) = true ∧ f64IsFinite (rHi.getD i.val 0#64) = true ∧
            rEx - (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤
              f64ValRat (rLo.getD i.val 0#64) ∧
            f64ValRat (rLo.getD i.val 0#64) ≤ rEx ∧ rEx ≤ f64ValRat (rHi.getD i.val 0#64) ∧
            f64ValRat (rHi.getD i.val 0#64) ≤ rEx + (K : Rat) *
              puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β := by
          intro i; have hi := hRes i; rw [hjEq, rangeSum_full_eq] at hi
          have hmul := Rat.mul_le_mul_of_nonneg_right hnzKR hdrStepNN
          have hrEq : B.res β i = P.y i - finSum (fun k => P.X i k * β k) := rfl
          rw [hrEq]; exact ⟨hi.1, hi.2.1, by grind, hi.2.2.2.1, hi.2.2.2.2.1, by grind⟩
        rw [hjEq] at hpenNZ
        exact card_pu_fit_comp_wp hAddHi hMulHi rfl rfl hVal hl0 hKp hMl0NN hMl0200 hBox
          hCard hrLoL hrHiL hResK hpenF hl0F hpenExK hl0ExK hpenLo hpenHiK hl0Lo hl0HiK
          (fun h => by have := hpenNZ h; have := hnzLeK P.p; omega) hmL hQ

/-- **Support-`K` Outward Primal Upper Completeness (`bwen_l0_card_primal_upper`, `<= std3`):** -/
public theorem bwen_l0_card_primal_upper_k_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64} {mem : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat) (K : Nat)
    {lam0Ws betaWs w2nWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    (hm : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) mem)
    (hVal : ValidatedProb ps pb P) (hl0 : L0CardValidProb P lam0)
    (hKp : K ≤ P.p) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ j : Fin P.p, lam0 j ≤ M_lam0)
    (hlamLen : lam0Ws.length = P.p) (hbetaLen : betaWs.length = P.p) (hw2nLen : w2nWs.length = 2 *
      P.n)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true)
    (hBoxB : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hCard : supportCount (fun j : Fin P.p => f64ValRat (betaWs.getD j.val 0#64)) ≤ K)
    (hQ : ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      f64IsFinite out'.P_hi = true → P.BoxFeas β →
      unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi →
      f64ValRat out'.P_hi ≤ pow2Z 890 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β +
        l0LeafPrimalFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 →
      f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β + l0CardPrimalFpErr Rg M_lam0 →
      Q (true, ()) m') :
    Func.wp Γ bwen_l0_card_primal_upper_body
      (probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ()) mem Q X := by
  unfold Func.wp bwen_l0_card_primal_upper_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw2nSp : array64 work2nPtr w2nWs =
      (array64 work2nPtr (w2nWs.take P.n) ⋆
        array64 (work2nPtr + ps.n * 8#64) (w2nWs.drop P.n)) := by
    have haddr : work2nPtr + BitVec.ofNat 64 (8 * P.n) = work2nPtr + ps.n * 8#64 := by
      congr 1; apply BitVec.eq_of_toNat_eq; unfold bwenMaxDim at hPnMax
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hPn]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [array64_split_at work2nPtr w2nWs P.n (by omega), haddr]
  have hmInit : CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs
      (w2nWs.take P.n) (w2nWs.drop P.n) out0 R mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
    rw [hw2nSp] at hm; unfold CardPuCMem; exact sep_cast hm (by sep_perm)
  clear hm; unfold CardPuCMem at hmInit
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64]) (fun (j, ()) => j.toNat ≤ P.p)
        (fun (j, ()) => P.p - j.toNat)
        (fun Jt hJt => by sym => fsteps; tactic => exact Nat.zero_le _)
        (fun Jt (j, ()) hjLe ihT => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjLt : j.toNat < P.p := by omega
            have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
            let jF : Fin P.p := ⟨j.toNat, hjLt⟩
            have hbE := getElem_eq_getD betaWs 0#64 (show j.toNat < betaWs.length by omega) rfl
            have hloE := getElem_eq_getD pb.loWs 0#64 (show j.toNat < pb.loWs.length by omega) rfl
            have hhiE := getElem_eq_getD pb.hiWs 0#64 (show j.toNat < pb.hiWs.length by omega) rfl
            have hdecLo := (hCoord jF).2.2.2.2.2.2.1; rw [hlo jF] at hdecLo
            dsimp only [jF] at hdecLo; unfold decodeLoBound at hdecLo
            have ⟨hloF, hloV⟩ : f64IsFinite (pb.loWs.getD j.toNat 0#64) = true ∧
                f64ValRat (pb.loWs.getD j.toNat 0#64) = loVal jF := by
              by_cases hf : f64IsFinite (pb.loWs.getD j.toNat 0#64) = true
              · simp only [hf, ↓reduceIte, Option.some.injEq] at hdecLo; exact ⟨hf, hdecLo⟩
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdecLo
                split at hdecLo <;> cases hdecLo
            have hdecHi := (hCoord jF).2.2.2.2.2.2.2; rw [hhi jF] at hdecHi
            dsimp only [jF] at hdecHi; unfold decodeHiBound at hdecHi
            have ⟨hhiF, hhiV⟩ : f64IsFinite (pb.hiWs.getD j.toNat 0#64) = true ∧
                f64ValRat (pb.hiWs.getD j.toNat 0#64) = hiVal jF := by
              by_cases hf : f64IsFinite (pb.hiWs.getD j.toNat 0#64) = true
              · simp only [hf, ↓reduceIte, Option.some.injEq] at hdecHi; exact ⟨hf, hdecHi⟩
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdecHi
                split at hdecHi <;> cases hdecHi
            have hfinM : (betaWs[j.toNat]'(by omega) &&& 9218868437227405312#64) ≠
                9218868437227405312#64 := (f64IsFinite_iff_expMask _).mp (hbE ▸ hBetaFin jF)
            have hleLo : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega))
                (betaWs[j.toNat]'(by omega)) = true := by
              rw [hloE, hbE]
              exact (fcmpLeaf_eq_rat_le hloF (hBetaFin jF)).mpr (by rw [hloV]; exact (hBoxB jF).1)
            have hleHi : fcmpLeaf .le .d (betaWs[j.toNat]'(by omega))
                (pb.hiWs[j.toNat]'(by omega)) = true := by
              rw [hbE, hhiE]
              exact (fcmpLeaf_eq_rat_le (hBetaFin jF) hhiF).mpr (by rw [hhiV]; exact (hBoxB jF).2)
            sym =>
              fstep
              ftactic =>
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hj1]; omega
                  · tactic => rw [hj1]; omega
                  all_goals (tactic =>
                    first
                    | exact absurd (by assumption) hfinM
                    | (have hF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega))
                        (betaWs[j.toNat]'(by omega)) = false := by assumption
                       rw [hleLo] at hF; cases hF)
                    | (have hF : fcmpLeaf .le .d (betaWs[j.toNat]'(by omega))
                        (pb.hiWs[j.toNat]'(by omega)) = false := by assumption
                       rw [hleHi] at hF; cases hF))
        · ftactic =>
            refine wp_loop_inv (ts := [i64])
              (fun (i, ()) mI =>
                i.toNat ≤ P.n ∧ ∃ rLo rHi : List (BitVec 64), rLo.length = P.n ∧ rHi.length = P.n ∧
                  (∀ k : Fin P.n, k.val < i.toNat →
                    rLo.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
                    rHi.getD k.val 0#64 = pb.yWs.getD k.val 0#64) ∧
                  CardPuCMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo rHi
                    out0 R mI)
              (fun (i, ()) _ => P.n - i.toNat)
              (fun J1 hJ1 => by
                sym => fsteps; tactic =>
                  exact ⟨Nat.zero_le _, w2nWs.take P.n, w2nWs.drop P.n, by simp [hw2nLen]; omega,
                    by simp [hw2nLen]; omega, fun _ h => by simp at h, hmInit⟩)
              (fun J1 (i, ()) mI ⟨hiLe, rLo, rHi, hrLoL, hrHiL, hInit, hmI⟩ ih1 => ?_)
            unfold CardPuCMem at hmI
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hiLt : i.toNat < P.n := by omega
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < P.n := by omega
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                  refine ⟨by rw [hi1]; omega,
                    rLo.set i.toNat (pb.yWs[i.toNat]'(by omega)),
                    rHi.set i.toNat (pb.yWs[i.toNat]'(by omega)),
                    by simp [hrLoL], by simp [hrHiL], fun k hk => ?_,
                    by unfold CardPuCMem; framecalc⟩
                  rw [hi1] at hk
                  rw [puC_list_set_getD rLo 0#64 i.toNat k.val _ (by omega),
                    puC_list_set_getD rHi 0#64 i.toNat k.val _ (by omega)]
                  by_cases hki : k.val = i.toNat
                  · simp only [hki, ↓reduceIte]
                    have hyE :=
                      getElem_eq_getD pb.yWs 0#64 (show i.toNat < pb.yWs.length by omega) rfl
                    exact ⟨hyE, hyE⟩
                  · simp only [hki, ↓reduceIte]; exact hInit k (by omega)
              · tactic =>
                  have hiEq : i.toNat = P.n := by omega
                  exact card_pu_main_comp_wp hAddHi hSubLo hSubHi hMulLo hMulHi rfl rfl rfl
                    hVal hl0 hKp hMl0NN hMl0200 hMl0Bd hlamLen hbetaLen hrLoL hrHiL hlamVal
                    hBetaFin hBoxB hCard (fun k => hInit k (by omega)) hmI hQ

#assert_std3 bwen_l0_card_primal_upper_k_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKComp
