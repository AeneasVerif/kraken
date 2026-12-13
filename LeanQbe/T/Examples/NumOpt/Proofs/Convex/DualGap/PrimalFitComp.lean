/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalRegComp
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalFitMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.PrimalFitComp`: Vectorized Residual-Norm Fit Completeness (`<= std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalFitComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalFitMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalRegComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

private c0_subexpr! puFitZeroSub from puFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_jnz, jnzT, to_group, entry, to_jnz, jnzT]

private c0_subexpr! puFitNnzSub from puFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_jnz, jnzT, to_group, entry, to_jnz, jnzF]

private theorem puMem_split_tmp_c {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (cell64 (outPtr + 32#64) outS.tmp_lo ⋆ cell64 (outPtr + 40#64) outS.tmp_hi ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
                array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 betaPtr betaWs ⋆ R))) m := by
  have hm1 : (BwenCertOutMem outPtr outS ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 betaPtr betaWs ⋆ R)) m := by
    unfold PuMem at hm; unfold BwenCertOutMem BwenCertOutStruct.toWords
    exact sep_cast hm (by ac_rfl)
  rw [bwenCertOutMem_split_tmp] at hm1
  exact sep_cast hm1 (by ac_rfl)

private theorem puMem_join_tmp_c {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {lo' hi' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
                array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 betaPtr betaWs ⋆ R))) m) :
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
      { outS with tmp_lo := lo', tmp_hi := hi' } R m := by
  have hm1 : (BwenCertOutMem outPtr { outS with tmp_lo := lo', tmp_hi := hi' } ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 betaPtr betaWs ⋆ R)) m := by
    rw [← bwenCertOutMem_join_tmp outPtr outS lo' hi']
    exact sep_cast hm (by ac_rfl)
  unfold BwenCertOutMem BwenCertOutStruct.toWords at hm1
  unfold PuMem; exact sep_cast hm1 (by ac_rfl)

private theorem puMem_view_r_a_c {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 work2nPtr rWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 aPtr aWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩⟩

private theorem puMem_view_a_a_c {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 aPtr aWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩⟩

private theorem pu_normSq_dim_c {n n' : Nat} (heq : n' = n) (ws : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (ws.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (ws.getD i.val 0#64)) := by
  subst heq; rfl

set_option maxHeartbeats 400000 in
private theorem pu_fit_zero_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr r2Raw etaN inv1mcHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out1 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Jr2 : Cont [f64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hOutState : PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64)) P.p 0 rWs3 aWs3)
    (hEntAll : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧
      (f64ValRat (rWs3.getD i.val 0#64)).abs ≤ (5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64 ∧
      f64IsFinite (aWs3.getD i.val 0#64) = true ∧
      (f64ValRat (aWs3.getD i.val 0#64)).abs ≤ (5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64)
    (hNormCtx : PuNormCtx P.n etaN inv1mcHi)
    (hr2RawF : f64IsFinite r2Raw = true) (hetaNF : f64IsFinite etaN = true)
    (hinvF : f64IsFinite inv1mcHi = true)
    (hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) *
          normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) + c_eta * eta64)
    (hrSumAbs : (f64ValRat r2Raw + f64ValRat etaN).abs ≤ pow2Z 950)
    (hRbaseStep : ∀ sumHi : BitVec 64,
      f64ValRat r2Raw + f64ValRat etaN ≤ f64ValRat sumHi →
      f64ValRat sumHi ≤ f64ValRat r2Raw + f64ValRat etaN +
        4 * u64 * (f64ValRat r2Raw + f64ValRat etaN).abs + 4 * eta64 →
      (f64ValRat inv1mcHi * f64ValRat sumHi).abs ≤ pow2Z 950 ∧
      ∀ baseHi : BitVec 64,
        f64ValRat inv1mcHi * f64ValRat sumHi ≤ f64ValRat baseHi →
        f64ValRat baseHi ≤ f64ValRat inv1mcHi * f64ValRat sumHi +
          4 * u64 * (f64ValRat inv1mcHi * f64ValRat sumHi).abs + 4 * eta64 →
        0 ≤ f64ValRat baseHi ∧
        f64ValRat baseHi ≤ normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) +
          (8 * (P.n : Rat) + 20 * ((P.p : Rat) + 1)) * (P.n : Rat) * u64 * ratSq Reg.M_r +
          16 * (P.n : Rat) * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 ∧
        f64ValRat baseHi ≤ (17 / 10) * (P.n : Rat) * ratSq Reg.M_r +
          22 * (P.n : Rat) * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 ∧
        f64ValRat baseHi ≤ pow2Z 890)
    (hm41 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4)
    (hJr2 : ∀ (r2_hi : BitVec 64),
      (f64IsFinite r2_hi = true ∧
        let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
        let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
        normSq (B.res β) ≤ f64ValRat r2_hi ∧
        f64ValRat r2_hi ≤ normSq (B.res β) +
          (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
          (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 ∧
        ∃ outJ : BwenCertOutStruct,
          PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R m4) →
      Jr2 (r2_hi, ()) m4) :
    wp Γ Q X (puFitZeroSub work2nPtr ps.n etaN inv1mcHi r2Raw (Jr2, ())) m4 := by
  unfold puFitZeroSub
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPnLt64 : P.n < 2 ^ 64 := by omega
  have hrL3 : rWs3.length = P.n := hOutState.2.2.1
  have hMr0 := Reg.M_r_nonneg
  have hm41u := hm41; dsimp only [PuMem] at hm41u
  have hResEqR : ∀ i : Fin P.n, B.res β i = rVec i := fun i =>
    (primalResRowState_zero_eq (primalResRowState_at_full hOutState i)
      (hEntAll i).1 (hEntAll i).2.2.1).1.symm
  have hNormEq : normSq (B.res β) = normSq rVec := finSum_congr fun k => by rw [hResEqR k]
  refine wp_join_same_eb (ts := [.bool])
    (fun xs => xs.1 = true → ∀ i : Fin P.n, rVec i = 0)
    (fun Jez hJez => ?_) (fun _ (exactZero, ()) hEz => ?_)
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
            (fun x => x) (fun (ez, _, ()) mB => mB = m4 ∧ (ez = true → ∀ i : Fin P.n, rVec i = 0))
            (fun x => x) (fun (zi, ()) => P.n - zi.toNat)
            (fun (zi, ()) mL => mL = m4 ∧ zi.toNat ≤ P.n ∧
              ∀ i : Fin P.n, i.val < zi.toNat → rVec i = 0)
            (fun _ _ _ ⟨hmB, hB⟩ => by subst hmB; sym => fsteps; tactic => exact hB)
            (fun _ _ (zi, ()) mL _ ihz ⟨hmL, hziLe, hziInv⟩ => ?_)
            (fun _ _ _ _ => by
              sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩)
          subst hmL
          sym =>
            fsteps_nogrp
            · tactic => exact ⟨rfl, fun h => nomatch h⟩
            · tactic =>
                have hziLt : zi.toNat < P.n := by omega
                exact (bv64_measure_sub1 hziLt hPnLt64).2.2
            · tactic =>
                have hziLt : zi.toNat < P.n := by omega
                obtain ⟨hzi1, hzi1Le, _⟩ := bv64_measure_sub1 hziLt hPnLt64
                refine ⟨rfl, hzi1Le, fun i hi => ?_⟩
                rw [hzi1] at hi
                by_cases hik : i.val = zi.toNat
                · have hgr :=
                    getElem_eq_getD rWs3 0#64 (i := zi.toNat) (j := i.val) (by omega) hik.symm
                  have hcf : fcmpLeaf .ne .d (rWs3[zi.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  by_cases hv0 : rVec i = 0
                  · exact hv0
                  · exfalso
                    have h1 := (fcmpLeaf_ne_zero_iff (hEntAll i).1).mpr hv0
                    rw [hgr] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
                · exact hziInv i (by omega)
            · tactic =>
                have hziEq : zi.toNat = P.n := nat_eq_of_le_not_lt hziLe (hPn ▸ (by assumption))
                exact ⟨rfl, fun _ i => hziInv i (by omega)⟩
      · tactic => exact fun h => nomatch h
  · peel_blocks
    refine wp_join_same_eb (ts := [f64])
      (fun xs => f64IsFinite xs.1 = true ∧
        normSq (B.res β) ≤ f64ValRat xs.1 ∧
        f64ValRat xs.1 ≤ normSq (B.res β) +
          (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
          (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64)
      (fun Jr2z hJr2z => ?_)
      (fun _ (r2Out, ()) ⟨hf, hlo', hub'⟩ => by
        peel_blocks; sym => fsteps; tactic => exact ⟨hf, hlo', hub', out1, hm41⟩)
    sym =>
      fsteps_nogrp
      · tactic =>
          have hezT : exactZero = true := (by assumption)
          have h0 : normSq (B.res β) = 0 := by
            rw [hNormEq]; unfold normSq
            rw [finSum_congr (g := fun _ => (0 : Rat))
              (fun i => by rw [hEz hezT i]; unfold ratSq; grind), finSum_zero]
          have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
            (show (0 : Rat) ≤ 16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1) by
              have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p); grind))
            (Rat.le_of_lt u64_pos)) (ratSq_nonneg Reg.M_r)
          have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
            (show (0 : Rat) ≤ 96 * ((P.p : Rat) + 1) by
              have := Rat.natCast_nonneg (a := P.p); grind))
            (by grind : 0 ≤ Reg.M_r + 1)) (Rat.le_of_lt eta64_pos)
          have hfz : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
          exact ⟨f64IsFinite_zero, by rw [h0, hfz]; exact Rat.le_refl,
            by rw [h0, hfz]; grind⟩
      · ftactic =>
          refine head_wp_call (vs := (r2Raw, etaN, ())) rfl
            (hAddHi (r2Raw, etaN, ()) m4 _ X
              ⟨hr2RawF, hetaNF, hrSumAbs, fun sumR hsumRF hsumRGe hsumRLe => ?_⟩)
          obtain ⟨hmulAbs, hRbaseF⟩ := hRbaseStep sumR hsumRGe hsumRLe
          clear hRbaseStep
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (inv1mcHi, sumR, ())) rfl
                (hMulHi (inv1mcHi, sumR, ()) m4 _ X
                  ⟨hinvF, hsumRF, hmulAbs, fun r2Out hr2OutF hr2OutGe hr2OutLe => ?_⟩)
              obtain ⟨_, hr2Diff, _, _⟩ := hRbaseF r2Out hr2OutGe hr2OutLe
              clear hRbaseF
              have hLo := pu_normSq_le hNormCtx hR2Bd' hsumRGe hr2OutGe
              have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
                (Rat.natCast_nonneg (a := P.n)))
                (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg Reg.M_r))
              have hnp := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
                (by have := Rat.natCast_nonneg (a := P.p); grind : 0 ≤ (P.p : Rat) + 1))
                (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg Reg.M_r))
              have hne := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
                (Rat.natCast_nonneg (a := P.n))
                (by have := Rat.natCast_nonneg (a := P.p); grind : 0 ≤ (P.p : Rat) + 1))
                (by grind : 0 ≤ Reg.M_r + 1)) (Rat.le_of_lt eta64_pos)
              sym => fsteps; tactic => rw [hNormEq]; exact ⟨hr2OutF, hLo, by grind⟩

private theorem puFit_nnz_ku_eta_abs {k : Nat} (hk : k ≤ bwenMaxDim) :
    (f64ValRat (f64OfInt ((k + 1 : Nat) : Int)) * f64ValRat 0x3CA0000000000000#64).abs ≤
      pow2Z 950 ∧
    (f64ValRat (f64OfInt (k : Int)) * f64ValRat 1#64).abs ≤ pow2Z 950 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hkf := uitofp64_exact_lt_2_53 (k + 1) (by omega)
  have hnf := uitofp64_exact_lt_2_53 k (by omega)
  refine ⟨?_, ?_⟩
  · rw [hkf.2, f64ValRat_u64, rat_abs_eq,
      ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))]
    have h21 : ((k + 1 : Nat) : Rat) ≤ pow2Z ((21 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 21]; exact Rat.natCast_le_natCast.mpr (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right h21 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((21 : Nat) : Int) * u64 = pow2Z (-32) := by
      unfold u64; rw [← pow2Z_add]; rfl
    exact Rat.le_trans (hpow ▸ hm) (pow2Z_le_of_le (by omega))
  · rw [hnf.2, f64ValRat_ivEta, rat_abs_eq,
      ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg (by have := eta64_pos; grind))]
    have h20 : (k : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right h20 (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
    have hpow : pow2Z ((20 : Nat) : Int) * (2 * eta64) = pow2Z (-1054) := by
      unfold eta64
      rw [show (-1054 : Int) = ((20 : Nat) : Int) + (-1074) by omega, pow2Z_add,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]
    exact Rat.le_trans (hpow ▸ hm) (pow2Z_le_of_le (by omega))

private theorem puFit_nnz_cs_pre {n p nnz : Nat} {res rVec : RVec n} {M_r : Rat}
    {r2Base coeffHi etaTermHi : BitVec 64}
    (hnnzLeP : nnz ≤ p)
    (hcUb : f64ValRat coeffHi ≤ (5 / 2) * ((nnz + 1 : Nat) : Rat) * u64)
    (heTUb : f64ValRat etaTermHi ≤ 7 * (nnz : Rat) * eta64)
    (hRresDiff : normSq rVec ≤ normSq res +
      6 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hr2BaseR : f64ValRat r2Base ≤ normSq rVec +
      (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      16 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) :
    f64ValRat coeffHi ≤ (5 / 2) * ((p : Rat) + 1) * u64 ∧
    f64ValRat etaTermHi ≤ 7 * (p : Rat) * eta64 ∧
    f64ValRat r2Base ≤ normSq res +
      (8 * (n : Rat) + 26 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
  refine ⟨?_, ?_, ?_⟩
  · have hm := Rat.mul_le_mul_of_nonneg_right
      (show ((nnz + 1 : Nat) : Rat) ≤ (p : Rat) + 1 by
        rw [Rat.natCast_add]; have := Rat.natCast_le_natCast.mpr hnnzLeP; grind)
      (Rat.le_of_lt u64_pos)
    grind
  · have hm := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr hnnzLeP) (Rat.le_of_lt eta64_pos)
    grind
  · have hsum := Rat.le_trans hr2BaseR
      (Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr hRresDiff))
    have hEqR : normSq res +
        6 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 +
        (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
        16 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        normSq res +
        (8 * (n : Rat) + 26 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
        22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      grind only
    exact hEqR ▸ hsum

private theorem puFit_nnz_cs_lo {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {nnz : Nat}
    {r2Base a2Hi rNormHi aNormHi sqrtNHi coeffHi etaTermHi : BitVec 64}
    {caNorm snEta errNormHi rErr crossHi err2Hi ceSum r2Fin : BitVec 64}
    (hnnz1 : 1 ≤ nnz) (hnnzM : nnz ≤ bwenMaxDim)
    (hOutState : PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
      P.p nnz rWs3 aWs3)
    (hCoeffs : PrimalRumpCoeffs nnz coeffHi etaTermHi)
    (hEntFin : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true)
    (hcoeffF : f64IsFinite coeffHi = true) (hetaTF : f64IsFinite etaTermHi = true)
    (hcNN : 0 ≤ f64ValRat coeffHi) (heTNN : 0 ≤ f64ValRat etaTermHi)
    (hr2BaseLo : normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) ≤ f64ValRat r2Base)
    (ha2HiLo : normSq (fun i : Fin P.n => f64ValRat (aWs3.getD i.val 0#64)) ≤ f64ValRat a2Hi)
    (hrNormNN : 0 ≤ f64ValRat rNormHi) (hrNormSq : f64ValRat r2Base ≤ ratSq (f64ValRat rNormHi))
    (haNormNN : 0 ≤ f64ValRat aNormHi) (haNormSq : f64ValRat a2Hi ≤ ratSq (f64ValRat aNormHi))
    (hsqrtNNN : 0 ≤ f64ValRat sqrtNHi) (hsqrtNSq : (P.n : Rat) ≤ ratSq (f64ValRat sqrtNHi))
    (hcaGe : f64ValRat coeffHi * f64ValRat aNormHi ≤ f64ValRat caNorm)
    (hsnGe : f64ValRat sqrtNHi * f64ValRat etaTermHi ≤ f64ValRat snEta)
    (herrGe : f64ValRat caNorm + f64ValRat snEta ≤ f64ValRat errNormHi)
    (hrErrGe : f64ValRat rNormHi * f64ValRat errNormHi ≤ f64ValRat rErr)
    (hcrossGe : 2 * f64ValRat rErr ≤ f64ValRat crossHi)
    (herr2Ge : f64ValRat errNormHi * f64ValRat errNormHi ≤ f64ValRat err2Hi)
    (hceGe : f64ValRat crossHi + f64ValRat err2Hi ≤ f64ValRat ceSum)
    (hr2FinGe : f64ValRat r2Base + f64ValRat ceSum ≤ f64ValRat r2Fin) :
    normSq ((P.toBwenProblem loVal hiVal hlo hhi hcurv).res
      (fun c => f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat r2Fin := by
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
  have hRowAll : ∀ i : Fin P.n,
      0 ≤ aVec i ∧ (B.res β i).abs ≤
        (rVec i).abs + (f64ValRat coeffHi * aVec i + f64ValRat etaTermHi) := fun i => by
    have hR := primalResRowState_rump_vec_err hnnz1
      (by have : bwenMaxDim = 1048576 := rfl; omega)
      (primalResRowState_at_full hOutState i) hCoeffs
      (hEntFin i).1 (hEntFin i).2 hcoeffF hetaTF
    exact ⟨hR.1, hR.2.2.2⟩
  have hErrNormGe : f64ValRat coeffHi * f64ValRat aNormHi +
      f64ValRat sqrtNHi * f64ValRat etaTermHi ≤ f64ValRat errNormHi :=
    Rat.le_trans
      (Rat.le_trans (Rat.add_le_add_right.mpr hcaGe) (Rat.add_le_add_left.mpr hsnGe)) herrGe
  have hCrossGe' : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤ f64ValRat crossHi :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrErrGe (by decide : (0 : Rat) ≤ 2)) hcrossGe
  have hTotGe' : f64ValRat r2Base + (f64ValRat crossHi + f64ValRat err2Hi) ≤ f64ValRat r2Fin :=
    Rat.le_trans (Rat.add_le_add_left.mpr hceGe) hr2FinGe
  have hB := primalFit_vec_bound hr2BaseLo ha2HiLo hcNN heTNN hRowAll
    hrNormNN hrNormSq haNormNN haNormSq hsqrtNNN hsqrtNSq
    hErrNormGe hCrossGe' herr2Ge hTotGe'
  rwa [rangeSum_full] at hB

set_option maxHeartbeats 500000 in
private theorem pu_fit_nnz_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr nnz r2Raw etaN inv1mcHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out1 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Jr2 : Cont [f64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hVal : ValidatedProb ps pb P) (hnnz1 : 1 ≤ nnz.toNat) (hnnzLeP : nnz.toNat ≤ P.p)
    (hMr421 : Reg.M_r ≤ pow2Z 421)
    (hOutState : PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
      P.p nnz.toNat rWs3 aWs3)
    (hMent0 : 0 ≤ (5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64)
    (hMentSq : (P.n : Rat) * ((5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64) *
      ((5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64) ≤ pow2Z 870)
    (hEntAll : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧
      (f64ValRat (rWs3.getD i.val 0#64)).abs ≤ (5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64 ∧
      f64IsFinite (aWs3.getD i.val 0#64) = true ∧
      (f64ValRat (aWs3.getD i.val 0#64)).abs ≤ (5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64)
    (hAnormBd : normSq (fun i : Fin P.n => f64ValRat (aWs3.getD i.val 0#64)) ≤
      (8 / 5) * (P.n : Rat) * ratSq Reg.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64)
    (hRresDiff : normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) ≤
      normSq ((P.toBwenProblem loVal hiVal hlo hhi hcurv).res
        (fun c => f64ValRat (betaWs.getD c.val 0#64))) +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * u64 * ratSq Reg.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64)
    (hNormCtx : PuNormCtx P.n etaN inv1mcHi)
    (hr2RawF : f64IsFinite r2Raw = true) (hetaNF : f64IsFinite etaN = true)
    (hinvF : f64IsFinite inv1mcHi = true)
    (hetaNN : 0 ≤ f64ValRat etaN) (hetaNUb : f64ValRat etaN ≤ 14 * (P.n : Rat) * eta64)
    (hinvNN : 0 ≤ f64ValRat inv1mcHi)
    (hinvUb : f64ValRat inv1mcHi ≤ 1 + 3 * (P.n : Rat) * u64 + 13 * u64)
    (hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) *
          normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) + c_eta * eta64)
    (hrSumAbs : (f64ValRat r2Raw + f64ValRat etaN).abs ≤ pow2Z 950)
    (hRbaseStep : ∀ sumHi : BitVec 64,
      f64ValRat r2Raw + f64ValRat etaN ≤ f64ValRat sumHi →
      f64ValRat sumHi ≤ f64ValRat r2Raw + f64ValRat etaN +
        4 * u64 * (f64ValRat r2Raw + f64ValRat etaN).abs + 4 * eta64 →
      (f64ValRat inv1mcHi * f64ValRat sumHi).abs ≤ pow2Z 950 ∧
      ∀ baseHi : BitVec 64,
        f64ValRat inv1mcHi * f64ValRat sumHi ≤ f64ValRat baseHi →
        f64ValRat baseHi ≤ f64ValRat inv1mcHi * f64ValRat sumHi +
          4 * u64 * (f64ValRat inv1mcHi * f64ValRat sumHi).abs + 4 * eta64 →
        0 ≤ f64ValRat baseHi ∧
        f64ValRat baseHi ≤ normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) +
          (8 * (P.n : Rat) + 20 * ((P.p : Rat) + 1)) * (P.n : Rat) * u64 * ratSq Reg.M_r +
          16 * (P.n : Rat) * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 ∧
        f64ValRat baseHi ≤ (17 / 10) * (P.n : Rat) * ratSq Reg.M_r +
          22 * (P.n : Rat) * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 ∧
        f64ValRat baseHi ≤ pow2Z 890)
    (hm41 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4)
    (hJr2 : ∀ (r2_hi : BitVec 64) (mJ : Mem 64),
      (f64IsFinite r2_hi = true ∧
        let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
        let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
        normSq (B.res β) ≤ f64ValRat r2_hi ∧
        f64ValRat r2_hi ≤ normSq (B.res β) +
          (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
          (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 ∧
        ∃ outJ : BwenCertOutStruct,
          PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJ) →
      Jr2 (r2_hi, ()) mJ) :
    wp Γ Q X (puFitNnzSub outPtr ps.n aPtr nnz (f64OfInt (ps.n.toNat : Int))
      etaN inv1mcHi r2Raw (Jr2, ())) m4 := by
  unfold puFitNnzSub
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hn1 : 1 ≤ P.n := P.hn.1; have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hp1 : 1 ≤ P.p := P.hp.1; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hrL3 : rWs3.length = P.n := hOutState.2.2.1
  have haL3 : aWs3.length = P.n := hOutState.2.2.2.1
  have hMr0 := Reg.M_r_nonneg
  have hnfExact := uitofp64_exact_lt_2_53 P.n (by omega)
  have hnnzAdd1 : (nnz + 1#64).toNat = nnz.toNat + 1 := bv64_add1_toNat nnz (by omega)
  have hkf := uitofp64_exact_lt_2_53 (nnz.toNat + 1) (by omega)
  have hnf := uitofp64_exact_lt_2_53 nnz.toNat (by omega)
  refine head_wp_call (vs := (r2Raw, etaN, ())) rfl
    (hAddHi (r2Raw, etaN, ()) m4 _ X
      ⟨hr2RawF, hetaNF, hrSumAbs, fun sumR hsumRF hsumRGe hsumRLe => ?_⟩)
  obtain ⟨hmulAbs, hRbaseF⟩ := hRbaseStep sumR hsumRGe hsumRLe
  clear hRbaseStep
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (inv1mcHi, sumR, ())) rfl
        (hMulHi (inv1mcHi, sumR, ()) m4 _ X
          ⟨hinvF, hsumRF, hmulAbs, fun r2Base hr2BaseF hr2BaseGe hr2BaseLe => ?_⟩)
      obtain ⟨hr2BaseNN, hr2BaseR, hr2BaseTot, hr2Base890⟩ := hRbaseF r2Base hr2BaseGe hr2BaseLe
      clear hRbaseF
      have hr2BaseLo := pu_normSq_le hNormCtx hR2Bd' hsumRGe hr2BaseGe
      have ⟨hkuAbs, hetaAbs⟩ := puFit_nnz_ku_eta_abs (k := nnz.toNat) (by omega)
      sym =>
       fsteps_nogrp
       ftactic =>
        refine head_wp_call
          (vs := (f64OfInt ((nnz.toNat + 1 : Nat) : Int), 0x3CA0000000000000#64, ()))
          (by simp only [vals, Arg.val, f64OfInt]
              rw [show (nnz + 1 : BitVec 64).toNat = nnz.toNat + 1 from hnnzAdd1]; rfl)
          (hMulHi (f64OfInt ((nnz.toNat + 1 : Nat) : Int), 0x3CA0000000000000#64, ()) m4 _ X
            ⟨hkf.1, f64IsFinite_u64, hkuAbs, fun kuHi hkuF hkuGe hkuLe => ?_⟩)
        rw [hkf.2, f64ValRat_u64] at hkuGe hkuLe
        rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg
          (Rat.le_of_lt u64_pos))] at hkuLe
        obtain ⟨hkuNN, h2kuAbs, hPre1⟩ := primalComp_pre_rump hnnz1 (by omega) hkuGe hkuLe
        sym =>
         fsteps_nogrp
         ftactic =>
          refine head_wp_call (vs := (0x4000000000000000#64, kuHi, ())) rfl
            (hMulHi (0x4000000000000000#64, kuHi, ()) m4 _ X
              ⟨f64IsFinite_two, hkuF, by rw [f64ValRat_two]; exact h2kuAbs,
                fun twoKuHi h2kuF h2kuGe h2kuLe => ?_⟩)
          rw [f64ValRat_two] at h2kuGe h2kuLe
          rw [rat_abs_eq, ite_eq_left (by grind)] at h2kuLe
          obtain ⟨_, hdenAbs', hPre2⟩ := hPre1 twoKuHi h2kuGe h2kuLe
          clear hPre1
          sym =>
           fsteps_nogrp
           ftactic =>
            refine head_wp_call (vs := (0x3FF0000000000000#64, twoKuHi, ())) rfl
              (hSubLo (0x3FF0000000000000#64, twoKuHi, ()) m4 _ X
                ⟨f64IsFinite_one, h2kuF, by rw [f64ValRat_one]; exact hdenAbs',
                  fun denomLo hdenF hdenGe hdenLe => ?_⟩)
            rw [f64ValRat_one] at hdenGe hdenLe
            rw [rat_abs_eq, ite_eq_left (by grind)] at hdenGe
            obtain ⟨hdenPos, hcoeffAbs'⟩ := hPre2 denomLo hdenGe
            clear hPre2
            sym =>
             fsteps_nogrp
             fjoin0_same False
             fsteps_nogrp
             · ftactic =>
                refine head_wp_call (vs := (kuHi, denomLo, ())) rfl
                  (hDivHi (kuHi, denomLo, ()) m4 _ X
                    ⟨hkuF, hdenF, by grind, hcoeffAbs',
                      fun coeffHi hcoeffF hcoeffGe hcoeffLe => ?_⟩)
                rw [rat_abs_eq, ite_eq_left (rat_div_nonneg hkuNN (by grind))] at hcoeffLe
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  refine head_wp_call (vs := (f64OfInt (nnz.toNat : Int), 1#64, ())) rfl
                    (hMulHi (f64OfInt (nnz.toNat : Int), 1#64, ()) m4 _ X
                      ⟨hnf.1, f64IsFinite_ivEta, hetaAbs,
                        fun etaTermHi hetaTF hetaTGe hetaTLe => ?_⟩)
                  rw [hnf.2, f64ValRat_ivEta] at hetaTGe hetaTLe
                  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg
                    (by have := eta64_pos; grind))] at hetaTLe
                  obtain ⟨_, hcNN, hcUb, heTNN, heTUb⟩ :=
                    primalComp_rump_coeffs_bounds hnnz1 (by omega)
                      hkuGe hkuLe h2kuGe h2kuLe hdenGe hcoeffGe hcoeffLe hetaTGe hetaTLe
                  have hCoeffs : PrimalRumpCoeffs nnz.toNat coeffHi etaTermHi :=
                    fun _ => ⟨kuHi, twoKuHi, denomLo, by grind, hkuGe, h2kuGe, hdenLe,
                      fun _ => hcoeffGe, fun _ => hetaTGe⟩
                  sym =>
                   fsteps_nogrp
                   ftactic =>
                    refine head_wp_call
                      (vs := (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                      (hDotNorm (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m4 _ X
                        ⟨aWs3, aWs3, out1.tmp_lo, out1.tmp_hi, _,
                          ((5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64),
                          ((5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64),
                          puMem_split_tmp_c hm41, fun _ hmR => puMem_view_a_a_c hmR,
                          by omega, by omega, by omega, by omega, hMent0, hMent0,
                          hPn.symm ▸ hMentSq, hPn.symm ▸ hMentSq,
                          fun i => ⟨(hEntAll ⟨i.val, by omega⟩).2.2.1,
                            (hEntAll ⟨i.val, by omega⟩).2.2.2,
                            (hEntAll ⟨i.val, by omega⟩).2.2.1,
                            (hEntAll ⟨i.val, by omega⟩).2.2.2⟩,
                          fun s2 a2Raw m5 hmDot2 _ ha2RawF ha2RawNN _ hA2Bd => ?_⟩)
                    let out2 : BwenCertOutStruct := { out1 with tmp_lo := s2, tmp_hi := a2Raw }
                    have hm5 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb
                        betaWs rWs3 aWs3 out2 R m5 := puMem_join_tmp_c hmDot2
                    clear hmDot2 hm41
                    have hm5u := hm5; dsimp only [PuMem] at hm5u
                    have hA2Bd' : ∃ d c_eta, d ≤ P.n ∧
                        c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
                        (f64ValRat a2Raw - normSq aVec).abs ≤
                          (ratPow (1 + u64) d - 1) * normSq aVec + c_eta * eta64 := by
                      obtain ⟨d, c, hd, hc, hbd⟩ := hA2Bd
                      refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩
                      rwa [pu_normSq_dim_c hPn aWs3] at hbd
                    obtain ⟨haSumAbs, hAbaseStep⟩ :=
                      puFit_norm_base_ub hn1 hnM hp1 hpM hMr0 hMr421 hAnormBd
                        ha2RawNN hA2Bd' hetaNN hetaNUb hinvNN hinvUb
                    dsimp only
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      refine head_wp_call (vs := (a2Raw, etaN, ())) rfl
                        (hAddHi (a2Raw, etaN, ()) m5 _ X
                          ⟨ha2RawF, hetaNF, haSumAbs,
                            fun sumA hsumAF hsumAGe hsumALe => ?_⟩)
                      obtain ⟨haMulAbs, hAbaseF⟩ := hAbaseStep sumA hsumAGe hsumALe
                      clear hAbaseStep
                      sym =>
                       fsteps_nogrp
                       ftactic =>
                        refine head_wp_call (vs := (inv1mcHi, sumA, ())) rfl
                          (hMulHi (inv1mcHi, sumA, ()) m5 _ X
                            ⟨hinvF, hsumAF, haMulAbs,
                              fun a2Hi ha2HiF ha2HiGe ha2HiLe => ?_⟩)
                        obtain ⟨ha2HiNN, _, ha2HiTot, ha2Hi890⟩ := hAbaseF a2Hi ha2HiGe ha2HiLe
                        clear hAbaseF
                        have ha2HiLo := pu_normSq_le hNormCtx hA2Bd' hsumAGe ha2HiGe
                        sym =>
                         fsteps_nogrp
                         ftactic =>
                          refine head_wp_call (vs := (r2Base, ())) rfl
                            (hSqrtHi (r2Base, ()) m5 _ X
                              ⟨hr2BaseF, hr2BaseNN,
                                Rat.le_trans hr2Base890 (pow2Z_le_of_le (by omega)),
                                fun rNormHi hrNormF hrNormNN hrNormSq hrNormUb => ?_⟩)
                          sym =>
                           fsteps_nogrp
                           ftactic =>
                            refine head_wp_call (vs := (a2Hi, ())) rfl
                              (hSqrtHi (a2Hi, ()) m5 _ X
                                ⟨ha2HiF, ha2HiNN,
                                  Rat.le_trans ha2Hi890 (pow2Z_le_of_le (by omega)),
                                  fun aNormHi haNormF haNormNN haNormSq haNormUb => ?_⟩)
                            sym =>
                             fsteps_nogrp
                             ftactic =>
                              refine head_wp_call (vs := (f64OfInt (P.n : Int), ()))
                                (by simp only [vals, Arg.val, f64OfInt, hPn])
                                (hSqrtHi (f64OfInt (P.n : Int), ()) m5 _ X
                                  ⟨hnfExact.1, by rw [hnfExact.2]; exact Rat.natCast_nonneg,
                                    by rw [hnfExact.2]
                                       have h20 : (P.n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
                                         rw [pow2Z_ofNat_eq 20]
                                         exact Rat.natCast_le_natCast.mpr hnM
                                       exact Rat.le_trans h20 (pow2Z_le_of_le (by omega)),
                                    fun sqrtNHi hsqrtNF hsqrtNNN hsqrtNSq hsqrtNUb => ?_⟩)
                              rw [hnfExact.2] at hsqrtNSq hsqrtNUb
                              obtain ⟨hcUbP, heUbP, hr2BaseDiff'⟩ :=
                                puFit_nnz_cs_pre hnnzLeP hcUb heTUb hRresDiff hr2BaseR
                              obtain ⟨hcaAbs, hsnAbs, hCS1⟩ :=
                                puFit_vec_cs_chain hn1 hnM hp1 hpM hMr0 hMr421
                                  hr2BaseNN hr2BaseDiff' hr2BaseTot hr2Base890
                                  ha2HiNN ha2HiTot ha2Hi890
                                  hrNormNN hrNormUb haNormNN haNormUb
                                  hsqrtNNN hsqrtNUb hcNN hcUbP heTNN heUbP
                              sym =>
                               fsteps_nogrp
                               ftactic =>
                                refine head_wp_call (vs := (coeffHi, aNormHi, ())) rfl
                                  (hMulHi (coeffHi, aNormHi, ()) m5 _ X
                                    ⟨hcoeffF, haNormF, hcaAbs,
                                      fun caNorm hcaF hcaGe hcaLe => ?_⟩)
                                sym =>
                                 fsteps_nogrp
                                 ftactic =>
                                  refine head_wp_call (vs := (sqrtNHi, etaTermHi, ())) rfl
                                    (hMulHi (sqrtNHi, etaTermHi, ()) m5 _ X
                                      ⟨hsqrtNF, hetaTF, hsnAbs,
                                        fun snEta hsnF hsnGe hsnLe => ?_⟩)
                                  obtain ⟨herrAbs, hCS2⟩ :=
                                    hCS1 caNorm hcaGe hcaLe snEta hsnGe hsnLe
                                  clear hCS1
                                  sym =>
                                   fsteps_nogrp
                                   ftactic =>
                                    refine head_wp_call (vs := (caNorm, snEta, ())) rfl
                                      (hAddHi (caNorm, snEta, ()) m5 _ X
                                        ⟨hcaF, hsnF, herrAbs,
                                          fun errNormHi herrF herrGe herrLe => ?_⟩)
                                    obtain ⟨hrErrAbs, herr2Abs, hCS3⟩ :=
                                      hCS2 errNormHi herrGe herrLe
                                    clear hCS2
                                    sym =>
                                     fsteps_nogrp
                                     ftactic =>
                                      refine head_wp_call (vs := (rNormHi, errNormHi, ())) rfl
                                        (hMulHi (rNormHi, errNormHi, ()) m5 _ X
                                          ⟨hrNormF, herrF, hrErrAbs,
                                            fun rErr hrErrF hrErrGe hrErrLe => ?_⟩)
                                      obtain ⟨h2rErrAbs, hCS4⟩ := hCS3 rErr hrErrGe hrErrLe
                                      clear hCS3
                                      sym =>
                                       fsteps_nogrp
                                       ftactic =>
                                        refine head_wp_call
                                          (vs := (0x4000000000000000#64, rErr, ())) rfl
                                          (hMulHi (0x4000000000000000#64, rErr, ()) m5 _ X
                                            ⟨f64IsFinite_two, hrErrF,
                                              by rw [f64ValRat_two]; exact h2rErrAbs,
                                              fun crossHi hcrossF hcrossGe hcrossLe => ?_⟩)
                                        rw [f64ValRat_two] at hcrossGe hcrossLe
                                        sym =>
                                         fsteps_nogrp
                                         ftactic =>
                                          refine head_wp_call
                                            (vs := (errNormHi, errNormHi, ())) rfl
                                            (hMulHi (errNormHi, errNormHi, ()) m5 _ X
                                              ⟨herrF, herrF, herr2Abs,
                                                fun err2Hi herr2F herr2Ge herr2Le => ?_⟩)
                                          obtain ⟨hceAbs, hCS5⟩ :=
                                            hCS4 crossHi hcrossGe hcrossLe err2Hi herr2Ge herr2Le
                                          clear hCS4
                                          sym =>
                                           fsteps_nogrp
                                           ftactic =>
                                            refine head_wp_call (vs := (crossHi, err2Hi, ())) rfl
                                              (hAddHi (crossHi, err2Hi, ()) m5 _ X
                                                ⟨hcrossF, herr2F, hceAbs,
                                                  fun ceSum hceF hceGe hceLe => ?_⟩)
                                            obtain ⟨hfinAbs, hCS6⟩ := hCS5 ceSum hceGe hceLe
                                            clear hCS5
                                            sym =>
                                             fsteps_nogrp
                                             ftactic =>
                                              refine head_wp_call (vs := (r2Base, ceSum, ())) rfl
                                                (hAddHi (r2Base, ceSum, ()) m5 _ X
                                                  ⟨hr2BaseF, hceF, hfinAbs,
                                                    fun r2Fin hr2FinF hr2FinGe hr2FinLe => ?_⟩)
                                              have hr2FinUb := hCS6 r2Fin hr2FinGe hr2FinLe
                                              clear hCS6
                                              have hr2FinLo : normSq (B.res β) ≤ f64ValRat r2Fin :=
                                                puFit_nnz_cs_lo hnnz1 (by omega)
                                                  hOutState hCoeffs
                                                  (fun i => ⟨(hEntAll i).1, (hEntAll i).2.2.1⟩)
                                                  hcoeffF hetaTF hcNN heTNN hr2BaseLo ha2HiLo
                                                  hrNormNN hrNormSq haNormNN haNormSq
                                                  hsqrtNNN hsqrtNSq hcaGe hsnGe herrGe hrErrGe
                                                  hcrossGe herr2Ge hceGe hr2FinGe
                                              sym =>
                                                fsteps
                                                tactic =>
                                                  exact ⟨hr2FinF, hr2FinLo, hr2FinUb, out2, hm5⟩
             · tactic =>
                have hgt := (fcmpLeaf_gt_zero_iff hdenF).mpr (by grind only)
                have hfl : fcmpLeaf .gt .d denomLo 0#64 = false := (by assumption)
                rw [hgt] at hfl; cases hfl
             · tactic => exact False.elim (not_iv_is_finite_false hdenF (by assumption))

private structure BoxP (P : Prop) : Prop where
  unbox : P

set_option maxHeartbeats 400000 in
public theorem pu_fit_comp_wp_cont {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 nnz : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hVal : ValidatedProb ps pb P)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hOutFull : PrimalResOuterComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
      Reg.M_y Reg.M_X Reg.M_β P.p nnz.toNat rWs3 aWs3)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRegK : ∀ (r2_hi : BitVec 64) (outJ : BwenCertOutStruct) (mJoin : Mem 64),
      f64IsFinite r2_hi = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      normSq (B.res β) ≤ f64ValRat r2_hi →
      f64ValRat r2_hi ≤ normSq (B.res β) +
        (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
        (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin →
      wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) mJoin) :
    wp Γ Q X (puFitSub probPtr betaPtr work2nPtr outPtr ps.n aPtr j3 nnz) m3 := by
  unfold puFitSub
  have hRegBox : BoxP (∀ (r2_hi : BitVec 64) (outJ : BwenCertOutStruct) (mJoin : Mem 64),
      f64IsFinite r2_hi = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      normSq (B.res β) ≤ f64ValRat r2_hi →
      f64ValRat r2_hi ≤ normSq (B.res β) +
        (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
        (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin →
      wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) mJoin) := ⟨hRegK⟩
  clear hRegK
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hn1 : 1 ≤ P.n := P.hn.1; have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hp1 : 1 ≤ P.p := P.hp.1; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnnzLeP : nnz.toNat ≤ P.p := hOutFull.2.1
  have hrL3 : rWs3.length = P.n := hOutFull.2.2.1
  have haL3 : aWs3.length = P.n := hOutFull.2.2.2.1
  have hMr0 := Reg.M_r_nonneg
  have hMr421 : Reg.M_r ≤ pow2Z 421 := by
    have hp20 : (P.p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
    have hXB : Reg.M_X * Reg.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul Reg.hMX Reg.hMβ Reg.hNoOverflow.1 Reg.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg Reg.hMX Reg.hMβ)
      hp20 hXB
    rw [← pow2Z_add] at hm
    have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
    have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
    unfold BwenBoxRegime.M_r; have := Reg.hNoOverflow.2.1; grind
  have hnfExact := uitofp64_exact_lt_2_53 P.n (by omega)
  have hOutState : PrimalResOuterInv P β P.p nnz.toNat rWs3 aWs3 :=
    ⟨hOutFull.1, hOutFull.2.1, hrL3, haL3, fun i => primalResRowComp_to_state (hOutFull.2.2.2.2 i)⟩
  obtain ⟨hMent0, hMentSq, hEntAll, hRnormBd, hAnormBd, hRresDiff⟩ :=
    puFit_rVec_aVec_bounds Reg hBoxFeas hOutFull
  obtain ⟨hnuAbs, hneAbs, hSc1⟩ := puFit_norm_scalar_chain hn1 hnM
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (f64OfInt (P.n : Int), 0x3CA0000000000000#64, ()))
        (by simp only [vals, Arg.val, f64OfInt, hPn]; rfl)
        (hMulHi (f64OfInt (P.n : Int), 0x3CA0000000000000#64, ()) m3 _ X
          ⟨hnfExact.1, f64IsFinite_u64, by rw [hnfExact.2, f64ValRat_u64]; exact hnuAbs,
            fun nuHi hnuF hnuGe hnuLe => ?_⟩)
      rw [hnfExact.2, f64ValRat_u64] at hnuGe hnuLe
      obtain ⟨hdenAbs, hSc2⟩ := hSc1 nuHi hnuGe hnuLe
      clear hSc1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (0x3FF0000000000000#64, nuHi, ())) rfl
            (hSubLo (0x3FF0000000000000#64, nuHi, ()) m3 _ X
              ⟨f64IsFinite_one, hnuF, by rw [f64ValRat_one]; exact hdenAbs,
                fun nDenLo hnDenF hnDenGe hnDenLe => ?_⟩)
          rw [f64ValRat_one] at hnDenGe hnDenLe
          obtain ⟨hnDen34, hcoeffAbs, hSc3⟩ := hSc2 nDenLo hnDenGe hnDenLe
          clear hSc2
          sym =>
            fsteps_nogrp
            fjoin0_same False
            fsteps_nogrp
            · ftactic =>
                refine head_wp_call (vs := (nuHi, nDenLo, ())) rfl
                  (hDivHi (nuHi, nDenLo, ()) m3 _ X
                    ⟨hnuF, hnDenF, by grind, hcoeffAbs,
                      fun nCoeffHi hnCoeffF hnCoeffGe hnCoeffLe => ?_⟩)
                obtain ⟨_, _, homcAbs, hSc4⟩ := hSc3 nCoeffHi hnCoeffGe hnCoeffLe
                clear hSc3
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (f64OfInt (P.n : Int), 1#64, ()))
                      (by simp only [vals, Arg.val, f64OfInt, hPn]; rfl)
                      (hMulHi (f64OfInt (P.n : Int), 1#64, ()) m3 _ X
                        ⟨hnfExact.1, f64IsFinite_ivEta,
                          by rw [hnfExact.2, f64ValRat_ivEta]; exact hneAbs,
                          fun nEtaNum hnEtaF hnEtaGe hnEtaLe => ?_⟩)
                    rw [hnfExact.2, f64ValRat_ivEta] at hnEtaGe hnEtaLe
                    obtain ⟨hetaDivAbs, hSc5⟩ := hSc4 nEtaNum hnEtaGe hnEtaLe
                    clear hSc4
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (nEtaNum, nDenLo, ())) rfl
                          (hDivHi (nEtaNum, nDenLo, ()) m3 _ X
                            ⟨hnEtaF, hnDenF, by grind, hetaDivAbs,
                              fun etaN hetaNF hetaNGe hetaNLe => ?_⟩)
                        obtain ⟨hetaNN, hetaNUb, hSc6⟩ := hSc5 etaN hetaNGe hetaNLe
                        clear hSc5
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (0x3FF0000000000000#64, nCoeffHi, ())) rfl
                              (hSubLo (0x3FF0000000000000#64, nCoeffHi, ()) m3 _ X
                                ⟨f64IsFinite_one, hnCoeffF, by rw [f64ValRat_one]; exact homcAbs,
                                  fun oneMcLo homcF homcGe homcLe => ?_⟩)
                            rw [f64ValRat_one] at homcGe homcLe
                            obtain ⟨homc34, hinvAbs, hSc7⟩ := hSc6 oneMcLo homcGe homcLe
                            clear hSc6
                            sym =>
                              fsteps_nogrp
                              fjoin0_same False
                              fsteps_nogrp
                              · ftactic =>
                                  refine head_wp_call (vs :=
                                    (0x3FF0000000000000#64, oneMcLo, ())) rfl
                                    (hDivHi (0x3FF0000000000000#64, oneMcLo, ()) m3 _ X
                                      ⟨f64IsFinite_one, homcF, by grind,
                                        by rw [f64ValRat_one]; exact hinvAbs,
                                        fun inv1mcHi hinvF hinvGe hinvLe => ?_⟩)
                                  rw [f64ValRat_one] at hinvGe hinvLe
                                  obtain ⟨hinvNN, hinvUb⟩ := hSc7 inv1mcHi hinvGe hinvLe
                                  clear hSc7
                                  sym =>
                                    fsteps_nogrp
                                    fjoin0_same False
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hNormCtx : PuNormCtx P.n etaN inv1mcHi := by
                                          have hetaN' : ((P.n : Rat) * eta64) / f64ValRat nDenLo ≤
                                              f64ValRat etaN := by
                                            have h1 : (P.n : Rat) * eta64 ≤ f64ValRat nEtaNum := by
                                              have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
                                                (Rat.le_of_lt eta64_pos)
                                              grind
                                            have hdenP : 0 < f64ValRat nDenLo := by grind
                                            exact Rat.le_trans
                                              (rat_div_le_div_of_nonneg_right h1 hdenP) hetaNGe
                                          exact ⟨nuHi, nDenLo, nCoeffHi, oneMcLo, hnuGe, hnDenLe,
                                            by grind, hnCoeffGe, hetaN', homcLe, by grind, hinvGe,
                                              hinvNN⟩
                                        refine head_wp_call
                                          (vs := (work2nPtr, aPtr, ps.n, outPtr + 32#64,
                                            outPtr + 40#64, ())) rfl
                                          (hDotNorm (work2nPtr, aPtr, ps.n, outPtr + 32#64,
                                            outPtr + 40#64, ()) m3 _ X
                                            ⟨rWs3, aWs3, out0.tmp_lo, out0.tmp_hi, _,
                                              ((5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64),
                                              ((5 / 4) * Reg.M_r + 2 * (P.p : Rat) * eta64),
                                              puMem_split_tmp_c hm4, fun _ hmR =>
                                                puMem_view_r_a_c hmR,
                                              by omega, by omega, by omega, by omega, hMent0,
                                                hMent0,
                                              hPn.symm ▸ hMentSq, hPn.symm ▸ hMentSq,
                                              fun i => hEntAll ⟨i.val, by omega⟩,
                                              fun s1 r2Raw m4 hmDot1 _ hr2RawF hr2RawNN _ hR2Bd =>
                                                ?_⟩)
                                        let out1 : BwenCertOutStruct :=
                                          { out0 with tmp_lo := s1, tmp_hi := r2Raw }
                                        have hm41 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps
                                          pb
                                            betaWs rWs3 aWs3 out1 R m4 := puMem_join_tmp_c hmDot1
                                        clear hmDot1 hm4 hm4u
                                        have hm41u := hm41; dsimp only [PuMem] at hm41u
                                        have hR2Bd' : ∃ d c_eta, d ≤ P.n ∧
                                            c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
                                            (f64ValRat r2Raw -
                                              normSq (fun i : Fin P.n =>
                                                f64ValRat (rWs3.getD i.val 0#64))).abs ≤
                                              (ratPow (1 + u64) d - 1) *
                                                normSq (fun i : Fin P.n =>
                                                  f64ValRat (rWs3.getD i.val 0#64)) +
                                                c_eta * eta64 := by
                                          obtain ⟨d, c, hd, hc, hbd⟩ := hR2Bd
                                          refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩
                                          rwa [pu_normSq_dim_c hPn rWs3] at hbd
                                        obtain ⟨hrSumAbs, hRbaseStep⟩ :=
                                          puFit_norm_base_ub hn1 hnM hp1 hpM hMr0 hMr421 hRnormBd
                                            hr2RawNN hR2Bd' hetaNN hetaNUb hinvNN hinvUb
                                        dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine wp_join_group (ts := [f64])
                                              (fun (r2_hi, ()) mJoin =>
                                                f64IsFinite r2_hi = true ∧
                                                normSq (B.res β) ≤ f64ValRat r2_hi ∧
                                                f64ValRat r2_hi ≤ normSq (B.res β) +
                                                  (P.n : Rat) * (16 * (P.n : Rat) +
                                                    64 * ((P.p : Rat) + 1)) *
                                                    u64 * ratSq Reg.M_r +
                                                  (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r +
                                                    1) * eta64 ∧
                                                ∃ outJ : BwenCertOutStruct,
                                                  PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb
                                                    betaWs rWs3 aWs3 outJ R mJoin)
                                              (fun _ (r2_hi, ()) mJoin ⟨hr2F, hr2Lo, hr2Ub, outJ,
                                                hmJ⟩ =>
                                                hRegBox.unbox r2_hi outJ mJoin hr2F hr2Lo hr2Ub hmJ)
                                              (fun Jr2 hJr2 => ?_)
                                            clear hRegBox
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hnnz0 : nnz.toNat = 0 := by
                                                    rw [show nnz = 0#64 from by assumption]; rfl
                                                  have hOut0 : PrimalResOuterInv P
                                                      (fun c => f64ValRat (betaWs.getD c.val 0#64))
                                                      P.p 0 rWs3 aWs3 :=
                                                    Eq.mp (congrArg (fun k =>
                                                      PrimalResOuterInv P β P.p k rWs3 aWs3) hnnz0)
                                                      hOutState
                                                  fsplit_wp (pu_fit_zero_comp_wp (Reg :=
                                                    Reg) hAddHi hMulHi
                                                    hVal hOut0 hEntAll hNormCtx hr2RawF hetaNF
                                                    hinvF hR2Bd' hrSumAbs hRbaseStep hm41
                                                    (fun r2_hi h => hJr2 (r2_hi, ()) m4 h))
                                              · ftactic =>
                                                  have hnnz1 : 1 ≤ nnz.toNat := by
                                                    have hne : nnz ≠ 0#64 := (by assumption)
                                                    have : nnz.toNat ≠ 0 :=
                                                      fun h => hne (BitVec.eq_of_toNat_eq h)
                                                    omega
                                                  fsplit_wp (pu_fit_nnz_comp_wp (Reg :=
                                                    Reg) hAddHi hSubLo hMulHi
                                                    hDivHi hSqrtHi hDotNorm hVal hnnz1 hnnzLeP
                                                      hMr421
                                                    hOutState hMent0 hMentSq hEntAll hAnormBd
                                                      hRresDiff
                                                    hNormCtx hr2RawF hetaNF hinvF hetaNN hetaNUb
                                                      hinvNN hinvUb
                                                    hR2Bd' hrSumAbs hRbaseStep hm41
                                                    (fun r2_hi mJ h => hJr2 (r2_hi, ()) mJ h))
                                    · tactic =>
                                        exact False.elim
                                          (not_iv_is_finite_false hetaNF (by assumption))
                                    · tactic =>
                                        exact False.elim
                                          (not_iv_is_finite_false hinvF (by assumption))
                              · tactic =>
                                  have hgt := (fcmpLeaf_gt_zero_iff homcF).mpr (by grind)
                                  have hfl : fcmpLeaf .gt .d oneMcLo 0#64 = false := (by assumption)
                                  rw [hgt] at hfl; cases hfl
                              · tactic =>
                                  exact False.elim (not_iv_is_finite_false homcF (by assumption))
            · tactic =>
                have hgt := (fcmpLeaf_gt_zero_iff hnDenF).mpr (by grind)
                have hfl : fcmpLeaf .gt .d nDenLo 0#64 = false := (by assumption)
                rw [hgt] at hfl; cases hfl
            · tactic => exact False.elim (not_iv_is_finite_false hnDenF (by assumption))


#assert_std3 pu_fit_comp_wp_cont

public theorem pu_fit_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 nnz : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hVal : ValidatedProb ps pb P) (hNg0 : P.ng = 0) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hOutFull : PrimalResOuterComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
      Reg.M_y Reg.M_X Reg.M_β P.p nnz.toNat rWs3 aWs3)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      (f64IsFinite pHi = true ∧ B.obj β ≤ f64ValRat pHi ∧
        f64ValRat pHi ≤ B.obj β + Reg.E_primal_hi) →
      Q (true, ()) m') :
    wp Γ Q X (puFitSub probPtr betaPtr work2nPtr outPtr ps.n aPtr j3 nnz) m3 :=
  pu_fit_comp_wp_cont (Reg := Reg) hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm hVal hBoxFeas
    hOutFull hm4 fun _r2_hi outJ _mJoin hr2F hr2Lo hr2Ub hmJ =>
      pu_reg_comp_wp (Reg := Reg) hAddHi hMulHi hVal hNg0 hbetaL hOutFull.2.2.1 hOutFull.2.2.2.1
        hBetaFin hBoxFeas hr2F hr2Lo hr2Ub hmJ fun rWs aWs pHi m' hr ha hm hres =>
          hRetTrue rWs aWs outJ pHi m' hr ha hm hres

#assert_std3 pu_fit_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalFitComp
