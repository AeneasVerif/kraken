/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.PrimalRegComp`: Regularizer & Final `P_hi` Completeness (`<= std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalRegComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

private structure BoxP (P : Prop) : Prop where
  unbox : P

public section
c0_subexpr! puResSub from bwen_primal_upper_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

c0_subexpr! puFitSub from puResSub at
  [to_group, body 0, to_jnz, jnzF]

c0_subexpr! puRegSub from puFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_jnz, jnzT, to_group, body 0]
end

private c0_subexpr! puGrpInnerSub from puRegSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

@[expose] public def PuMem (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) m

private theorem regime_res_abs_le {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (i : Fin n) : (B.res β i).abs ≤ R.M_r := by
  unfold BwenProblem.res BwenProblem.matVec vecSub BwenBoxRegime.M_r
  have h1 := rat_abs_add_le (B.y i) (-(finSum fun j : Fin p => B.X i j * β j))
  rw [rat_abs_neg, show B.y i + -(finSum fun j : Fin p => B.X i j * β j) =
    B.y i - finSum fun j : Fin p => B.X i j * β j by grind] at h1
  have h2 : (finSum fun j : Fin p => B.X i j * β j).abs ≤ (p : Rat) * R.M_X * R.M_β := by
    have ha := finSum_abs_le_l1 (fun j : Fin p => B.X i j * β j)
    unfold l1Norm at ha
    have hb : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤
        finSum (fun _ : Fin p => R.M_X * R.M_β) := by
      refine finSum_le fun j => ?_
      rw [rat_abs_mul]
      have hβj : (β j).abs ≤ R.M_β := by
        have ⟨hl, hh⟩ := hBox j; have ⟨hlB, hhB⟩ := R.hbox j
        rw [rat_abs_le_iff] at hlB hhB ⊢; grind
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) hβj
    rw [finSum_const] at hb
    have hmul : (p : Rat) * (R.M_X * R.M_β) = (p : Rat) * R.M_X * R.M_β := by grind
    grind
  have := R.hy i; grind

private theorem regime_pen_coord_bd {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (c : Fin p) :
    0 ≤ B.penCoord c (β c) ∧ B.penCoord c (β c) ≤ R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β := by
  have h1 := R.hlam c; have h2 := R.hlamNN c; have h3 := R.hrhoHi c; have h4 := B.hrho c
  have h5 : (β c).abs ≤ R.M_β := by
    have ⟨hl, hh⟩ := hBox c; have ⟨hlB, hhB⟩ := R.hbox c
    rw [rat_abs_le_iff] at hlB hhB ⊢; grind
  have hpos : 0 ≤ ratPosPart (β c) ∧ ratPosPart (β c) ≤ R.M_β := by
    unfold ratPosPart; rw [rat_abs_le_iff] at h5; split <;> grind
  have hneg : 0 ≤ ratNegPart (β c) ∧ ratNegPart (β c) ≤ R.M_β := by
    unfold ratNegPart; rw [rat_abs_le_iff] at h5; split <;> grind
  have hlpB : B.lamPos c * ratPosPart (β c) ≤ R.M_lam * R.M_β :=
    rat_mul_le_mul h2.1 hpos.1 h1.1 hpos.2
  have hlnB : B.lamNeg c * ratNegPart (β c) ≤ R.M_lam * R.M_β :=
    rat_mul_le_mul h2.2 hneg.1 h1.2 hneg.2
  have hl1 : B.lamPos c * ratPosPart (β c) + B.lamNeg c * ratNegPart (β c) ≤ R.M_lam * R.M_β := by
    unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
    by_cases h0 : 0 ≤ β c
    · by_cases h0' : β c ≤ 0
      · have hz : β c = 0 := by grind
        rw [hz]; simp only [Rat.le_refl, ↓reduceIte]
        have := Rat.mul_nonneg R.hMlam R.hMβ; grind
      · simp only [h0, h0', ↓reduceIte] at hlpB ⊢; grind
    · have h0' : β c ≤ 0 := by grind
      simp only [h0, h0', ↓reduceIte] at hlnB ⊢; grind
  have hb2 : ratSq (β c) ≤ ratSq R.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_β, ite_eq_left R.hMβ]; exact h5)
  have hrB : (B.rho c / 2) * ratSq (β c) ≤ R.M_ρ * ratSq R.M_β := by
    have hm := rat_mul_le_mul h4 (ratSq_nonneg _) h3 hb2
    have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind
  have hnn1 := Rat.mul_nonneg h2.1 hpos.1; have hnn2 := Rat.mul_nonneg h2.2 hneg.1
  have hnn3 := Rat.mul_nonneg (rat_div_nonneg h4 (by decide : (0 : Rat) < 2)) (ratSq_nonneg (β c))
  unfold BwenProblem.penCoord; exact ⟨by grind, by grind⟩

set_option maxHeartbeats 500000 in
private theorem pu_grp_inner_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr reg_hi g g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hg0Eq : g0 = 0#64) (hg1Eq : g1.toNat = P.p) (hg0 : g = 0#64)
    (hreg0 : reg_hi = 0#64)
    (hJ5 : ∀ (j5 : BitVec 64) (regF : BitVec 64),
      f64IsFinite regF = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat regF →
      f64ValRat regF ≤ finSum (fun c => B.penCoord c (β c)) +
        (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) →
      J5 (j5, regF, 1#64, ()) m3) :
    wp Γ Q X (puGrpInnerSub probPtr betaPtr (J5, ()) reg_hi g g0 g1 0#32 0#64) m3 := by
  unfold puGrpInnerSub
  subst hg0Eq hg0 hreg0
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  rcases hVal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, _, _, _, _, _, hC, _,
    _⟩
  have hp1 := P.hp.1; have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hMreg625 := regime_M_reg_le_625 Reg
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ Reg.M_β := fun c => by
    have ⟨hloC, hhiC⟩ := hBoxFeas c; have ⟨hlB, hhB⟩ := Reg.hbox c
    rw [rat_abs_le_iff] at hlB hhB ⊢; grind
  have hPenBd : ∀ c : Fin P.p, 0 ≤ B.penCoord c (β c) ∧
      B.penCoord c (β c) ≤ Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β :=
    fun c => regime_pen_coord_bd Reg hBoxFeas c
  have h1leP : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hLBleReg : Reg.M_lam * Reg.M_β ≤ Reg.M_reg := by
    have h1 := Rat.mul_nonneg Reg.hMlam Reg.hMβ
    have h2 := Rat.mul_nonneg Reg.hMρ (ratSq_nonneg Reg.M_β)
    have hm :=
      Rat.mul_le_mul_of_nonneg_right h1leP (by grind : 0 ≤
      Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β)
    unfold BwenBoxRegime.M_reg; grind
  have hRBleReg : Reg.M_ρ * ratSq Reg.M_β ≤ Reg.M_reg := by
    have h1 := Rat.mul_nonneg Reg.hMlam Reg.hMβ
    have h2 := Rat.mul_nonneg Reg.hMρ (ratSq_nonneg Reg.M_β)
    have hm :=
      Rat.mul_le_mul_of_nonneg_right h1leP (by grind : 0 ≤
      Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β)
    unfold BwenBoxRegime.M_reg; grind
  dsimp only [PuMem] at hm4
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (j5a, regC, _, _, ()) => j5a.toNat ≤ P.p ∧ f64IsFinite regC = true ∧
      rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) ≤ f64ValRat regC ∧
      f64ValRat regC ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
        (j5a.toNat : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64))
    (fun (j5a, _, _, _, ()) => P.p - j5a.toNat)
    (fun J5a hJ5a => ?_) (fun J5a (j5a, regC, l1Hi, l2sqHi, ()) hinv5a ih5a => ?_)
  · sym =>
      fsteps
      tactic =>
        refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_, ?_⟩
        · change rangeSum 0 0 (fun c => B.penCoord c (β c)) ≤ f64ValRat 0#64
          rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
        · change f64ValRat 0#64 ≤ rangeSum 0 0 (fun c => B.penCoord c (β c)) +
            ((0 : Nat) : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64)
          rw [rangeSum_empty, f64ValRat_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  rcases hinv5a with ⟨hjLe, hregF, hregLo, hregUb⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : j5a.toNat < P.p := by omega
        let cF : Fin P.p := ⟨j5a.toNat, hjLt⟩
        have hgb : betaWs[j5a.toNat]'(by omega) = betaWs.getD j5a.toNat 0#64 :=
          getElem_eq_getD betaWs 0#64 (by omega) rfl
        have hbjF : f64IsFinite (betaWs[j5a.toNat]'(by omega)) = true := hgb.symm ▸ hBetaFin cF
        have hbjV : f64ValRat (betaWs[j5a.toNat]'(by omega)) = β cF := by rw [hgb]
        have hCj := hC cF
        have hPrevNN : 0 ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) :=
          rangeSum_nonneg fun c _ _ => (hPenBd c).1
        have hPrevBd : rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) ≤ Reg.M_reg := by
          have h1 : rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) ≤
              finSum (fun _ : Fin P.p => Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β) := by
            unfold rangeSum; refine finSum_le fun c => ?_; split
            · exact (hPenBd c).2
            · have := Rat.mul_nonneg Reg.hMlam Reg.hMβ
              have := Rat.mul_nonneg Reg.hMρ (ratSq_nonneg Reg.M_β); grind
          rwa [finSum_const] at h1
        let P_reg1 (reg1 : BitVec 64) : Prop :=
          f64IsFinite reg1 = true ∧
          rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
            (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) ≤ f64ValRat reg1 ∧
          f64ValRat reg1 ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
            (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) +
            (j5a.toNat : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) +
            20 * u64 * Reg.M_reg + 12 * (Reg.M_ρ + 1) * eta64
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
          (fun Jr1 hJr1 => ?_) (fun _ (reg1, ()) hreg1 => ?_)
        · refine wp_join0_same_eb (0 < β cF → B.lamPos cF = 0)
            (fun Je1 hJe1 => ?_) (fun _ hLp0 => ?_)
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hglp :=
                    getElem_eq_getD pb.lpWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                  have hlpF : f64IsFinite (pb.lpWs[j5a.toNat]'(by omega)) = true :=
                    hglp.symm ▸ hCj.1
                  have hlpV : f64ValRat (pb.lpWs[j5a.toNat]'(by omega)) = B.lamPos cF :=
                    hglp.symm ▸ hCj.2.1
                  have hbPos : 0 < β cF := hbjV ▸ (fcmpLeaf_gt_zero_iff hbjF).mp (by assumption)
                  have hL1 :=
                    primalComp_reg_l1_ub (by omega) Reg.hMlam Reg.hMβ Reg.M_reg_nonneg Reg.hMρ
                    Reg.hNoOverflow.2.2.2.1 Reg.hNoOverflow.2.2.1 Reg.hNoOverflow.2.2.2.2.1
                    hLBleReg hMreg625 (hlpV.symm ▸ (Reg.hlamNN cF).1) (hlpV.symm ▸ (Reg.hlam cF).1)
                    (hbjV.symm ▸ Rat.le_of_lt hbPos)
                    (by rw [hbjV]; have := hβBd cF; rw [rat_abs_le_iff] at this; grind)
                    hPrevNN hPrevBd hregLo hregUb
                  refine head_wp_call (vs := (pb.lpWs[j5a.toNat]'(by omega),
                    betaWs[j5a.toNat]'(by omega), ())) rfl
                    (hMulHi (pb.lpWs[j5a.toNat]'(by omega),
                    betaWs[j5a.toNat]'(by omega),
                      ()) m3 _ X ⟨hlpF, hbjF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
                  obtain ⟨hsum950, hAddStep⟩ := hL1.2 prod hpGe hpLe
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call (vs := (regC, prod, ())) rfl
                        (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950,
                          fun reg1 hr1F hr1Ge hr1Le => ?_⟩)
                      obtain ⟨hLo1, hUb1⟩ := hAddStep reg1 hr1Ge hr1Le
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨hr1F, ?_, ?_⟩ <;>
                          · unfold ratPosPart ratNegPart
                            rw [hlpV, hbjV] at hLo1 hUb1
                            simp only [show 0 ≤
                              β cF by grind, show ¬(β cF ≤ 0) by grind, ↓reduceIte]
                            grind
              · tactic =>
                  intro _
                  have hglp :=
                    getElem_eq_getD pb.lpWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                  by_cases h0 : B.lamPos cF = 0
                  · exact h0
                  · exfalso
                    have hpos : 0 < f64ValRat (pb.lpWs[j5a.toNat]'(by omega)) := by
                      rw [hglp]; have hEq : B.lamPos cF = P.lamPos cF := rfl
                      have := (Reg.hlamNN cF).1; have := hCj.2.1; grind
                    have h1 := (fcmpLeaf_gt_zero_iff (hglp.symm ▸ hCj.1)).mpr hpos
                    have hcf : fcmpLeaf .gt .d (pb.lpWs[j5a.toNat]'(by omega)) 0#64 = false := by
                      assumption
                    rw [h1] at hcf; cases hcf
              · tactic =>
                  intro hgt; exfalso
                  have h1 := (fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ hgt)
                  have hcf : fcmpLeaf .gt .d (betaWs[j5a.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  rw [h1] at hcf; cases hcf
          peel_blocks
          refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
            (fun Jr1' hJr1' => ?_)
            (fun _ (reg1, ()) hreg1' => by peel_blocks; sym => fsteps)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hgln :=
                  getElem_eq_getD pb.lnWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                have hlnF : f64IsFinite (pb.lnWs[j5a.toNat]'(by omega)) = true :=
                  hgln.symm ▸ hCj.2.2.1
                have hlnV : f64ValRat (pb.lnWs[j5a.toNat]'(by omega)) = B.lamNeg cF :=
                  hgln.symm ▸ hCj.2.2.2.1
                have hbNeg : β cF < 0 := hbjV ▸ (fcmpLeaf_lt_zero_iff hbjF).mp (by assumption)
                have hnbF : f64IsFinite ((betaWs[j5a.toNat]'(by omega)) ^^^ 0x8000000000000000#64) =
                  true := by
                  rwa [f64IsFinite_fneg]
                have hnbV : f64ValRat ((betaWs[j5a.toNat]'(by omega)) ^^^ 0x8000000000000000#64) =
                  -β cF := by
                  rw [f64ValRat_neg, hbjV]
                have hL1 :=
                  primalComp_reg_l1_ub (by omega) Reg.hMlam Reg.hMβ Reg.M_reg_nonneg Reg.hMρ
                  Reg.hNoOverflow.2.2.2.1 Reg.hNoOverflow.2.2.1 Reg.hNoOverflow.2.2.2.2.1
                  hLBleReg hMreg625 (hlnV.symm ▸ (Reg.hlamNN cF).2) (hlnV.symm ▸ (Reg.hlam cF).2)
                  (by rw [hnbV]; grind)
                  (by rw [hnbV]; have := hβBd cF; rw [rat_abs_le_iff] at this; grind)
                  hPrevNN hPrevBd hregLo hregUb
                refine head_wp_call (vs := (pb.lnWs[j5a.toNat]'(by omega),
                  (betaWs[j5a.toNat]'(by omega)) ^^^ 0x8000000000000000#64, ())) rfl
                  (hMulHi (pb.lnWs[j5a.toNat]'(by omega),
                  (betaWs[j5a.toNat]'(by omega)) ^^^ 0x8000000000000000#64,
                    ()) m3 _ X ⟨hlnF, hnbF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
                obtain ⟨hsum950, hAddStep⟩ := hL1.2 prod hpGe hpLe
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (regC, prod, ())) rfl
                      (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950,
                        fun reg1 hr1F hr1Ge hr1Le => ?_⟩)
                    obtain ⟨hLo1, hUb1⟩ := hAddStep reg1 hr1Ge hr1Le
                    sym =>
                      fsteps
                      tactic =>
                        refine ⟨hr1F, ?_, ?_⟩ <;>
                        · unfold ratPosPart ratNegPart
                          rw [hlnV, hnbV] at hLo1 hUb1
                          simp only [show ¬(0 ≤ β cF) by grind, show β cF ≤ 0 by grind, ↓reduceIte]
                          grind
            · tactic =>
                have hgln :=
                  getElem_eq_getD pb.lnWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                have hLn0 : β cF < 0 → B.lamNeg cF = 0 := fun _ => by
                  by_cases h0 : B.lamNeg cF = 0
                  · exact h0
                  · exfalso
                    have hpos : 0 < f64ValRat (pb.lnWs[j5a.toNat]'(by omega)) := by
                      rw [hgln]; have hEq : B.lamNeg cF = P.lamNeg cF := rfl
                      have := (Reg.hlamNN cF).2; have := hCj.2.2.2.1; grind
                    have h1 := (fcmpLeaf_gt_zero_iff (hgln.symm ▸ hCj.2.2.1)).mpr hpos
                    have hcf : fcmpLeaf .gt .d (pb.lnWs[j5a.toNat]'(by omega)) 0#64 = false := by
                      assumption
                    rw [h1] at hcf; cases hcf
                have hzero : B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) =
                  0 := by
                  unfold ratPosPart ratNegPart
                  by_cases hgt : 0 < β cF
                  · simp only [show 0 ≤
                      β cF by grind, show ¬(β cF ≤ 0) by grind, ↓reduceIte, hLp0 hgt]; grind
                  · by_cases hlt : β cF < 0
                    · simp only [show ¬(0 ≤ β cF) by grind, show β cF ≤
                        0 by grind, ↓reduceIte, hLn0 hlt]; grind
                    · have h0 : β cF = 0 := by grind
                      simp [h0]; grind
                have h1 :=
                  Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) Reg.M_reg_nonneg
                have h2 := Rat.mul_nonneg (by have := Reg.hMρ; grind : 0 ≤ 12 * (Reg.M_ρ + 1))
                  (Rat.le_of_lt eta64_pos)
                exact ⟨hregF, by rw [hzero]; grind, by rw [hzero]; grind⟩
            · tactic =>
                have hLn0 : β cF < 0 → B.lamNeg cF = 0 := fun hlt => by
                  exfalso
                  have h1 := (fcmpLeaf_lt_zero_iff hbjF).mpr (hbjV.symm ▸ hlt)
                  have hcf : fcmpLeaf .lt .d (betaWs[j5a.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  rw [h1] at hcf; cases hcf
                have hzero : B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) =
                  0 := by
                  unfold ratPosPart ratNegPart
                  by_cases hgt : 0 < β cF
                  · simp only [show 0 ≤
                      β cF by grind, show ¬(β cF ≤ 0) by grind, ↓reduceIte, hLp0 hgt]; grind
                  · by_cases hlt : β cF < 0
                    · simp only [show ¬(0 ≤ β cF) by grind, show β cF ≤
                        0 by grind, ↓reduceIte, hLn0 hlt]; grind
                    · have h0 : β cF = 0 := by grind
                      simp [h0]; grind
                have h1 :=
                  Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) Reg.M_reg_nonneg
                have h2 := Rat.mul_nonneg (by have := Reg.hMρ; grind : 0 ≤ 12 * (Reg.M_ρ + 1))
                  (Rat.le_of_lt eta64_pos)
                exact ⟨hregF, by rw [hzero]; grind, by rw [hzero]; grind⟩
        -- Join B: quadratic ridge `(rho / 2) * b^2`
        peel_blocks
        rcases hreg1 with ⟨hreg1F, hreg1Lo, hreg1Ub⟩
        let P_reg2 (reg2 : BitVec 64) : Prop :=
          f64IsFinite reg2 = true ∧
          rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) ≤ f64ValRat reg2 ∧
          f64ValRat reg2 ≤ rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) +
            ((j5a.toNat + 1 : Nat) : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64)
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg2 xs.1)
          (fun Jr2 hJr2 => ?_) (fun _ (reg2, ()) hreg2 => ?_)
        · sym =>
            fsteps_nogrp
            · ftactic =>
                have hgrho :=
                  getElem_eq_getD pb.rhoWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                have hrhoF : f64IsFinite (pb.rhoWs[j5a.toNat]'(by omega)) = true :=
                  hgrho.symm ▸ hCj.2.2.2.2.1
                have hrhoV : f64ValRat (pb.rhoWs[j5a.toNat]'(by omega)) = B.rho cF :=
                  hgrho.symm ▸ hCj.2.2.2.2.2.1
                have hPrev1NN : 0 ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
                    (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) := by
                  have h2 := Reg.hlamNN cF
                  have hp : 0 ≤ ratPosPart (β cF) := by unfold ratPosPart; split <;> grind
                  have hn : 0 ≤ ratNegPart (β cF) := by unfold ratNegPart; split <;> grind
                  have := Rat.mul_nonneg h2.1 hp; have := Rat.mul_nonneg h2.2 hn; grind
                have hPrev1Bd : rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
                    (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) ≤
                      Reg.M_reg := by
                  have hstep : rangeSum 0 (j5a.toNat + 1) (fun c =>
                    B.penCoord c (β c)) ≤ Reg.M_reg := by
                    have h1 : rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) ≤
                        finSum (fun _ : Fin P.p =>
                          Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β) := by
                      unfold rangeSum; refine finSum_le fun c => ?_; split
                      · exact (hPenBd c).2
                      · have := Rat.mul_nonneg Reg.hMlam Reg.hMβ
                        have := Rat.mul_nonneg Reg.hMρ (ratSq_nonneg Reg.M_β); grind
                    rwa [finSum_const] at h1
                  rw [rangeSum_step (Nat.zero_le _) hjLt] at hstep
                  have hrNN :=
                    Rat.mul_nonneg (rat_div_nonneg (B.hrho cF) (by decide : (0 : Rat) <
                    2)) (ratSq_nonneg (β cF))
                  have hpenDef : B.penCoord ⟨j5a.toNat, hjLt⟩ (β ⟨j5a.toNat, hjLt⟩) =
                      B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) +
                        (B.rho cF / 2) * ratSq (β cF) := rfl
                  rw [hpenDef] at hstep; grind
                have hRho := primalComp_reg_rho_ub (by omega) Reg.hMβ Reg.hMρ Reg.M_reg_nonneg
                  Reg.hNoOverflow.2.2.1 Reg.hNoOverflow.2.2.2.2.1 hRBleReg hMreg625
                  (hrhoV.symm ▸ B.hrho cF) (hrhoV.symm ▸ Reg.hrhoHi cF) (hbjV.symm ▸ hβBd cF)
                  hPrev1NN hPrev1Bd hreg1Lo hreg1Ub
                refine head_wp_call (vs := (betaWs[j5a.toNat]'(by omega),
                  betaWs[j5a.toNat]'(by omega), ())) rfl
                  (hMulHi (betaWs[j5a.toNat]'(by omega),
                  betaWs[j5a.toNat]'(by omega),
                    ()) m3 _ X ⟨hbjF, hbjF, hRho.1, fun b2 hb2F hb2Ge hb2Le => ?_⟩)
                obtain ⟨hrb950, hStepRb⟩ := hRho.2 b2 hb2Ge hb2Le
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (pb.rhoWs[j5a.toNat]'(by omega), b2, ())) rfl
                      (hMulHi (pb.rhoWs[j5a.toNat]'(by omega), b2, ()) m3 _ X ⟨hrhoF, hb2F, hrb950,
                        fun rb2 hrbF hrbGe hrbLe => ?_⟩)
                    obtain ⟨hh950, hStepH⟩ := hStepRb rb2 hrbGe hrbLe
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (0x3FE0000000000000#64, rb2, ())) rfl
                          (hMulHi (0x3FE0000000000000#64, rb2, ()) m3 _ X ⟨f64IsFinite_half, hrbF,
                            by rw [f64ValRat_half]; exact hh950,
                            fun halfRb2 hhF hhGe hhLe => ?_⟩)
                        rw [f64ValRat_half] at hhGe hhLe
                        obtain ⟨hsum950, hStepAdd⟩ := hStepH halfRb2 hhGe hhLe
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (reg1, halfRb2, ())) rfl
                              (hAddHi (reg1, halfRb2, ()) m3 _ X ⟨hreg1F, hhF, hsum950,
                                fun reg2 hr2F hr2Ge hr2Le => ?_⟩)
                            obtain ⟨hLo2, hUb2⟩ := hStepAdd reg2 hr2Ge hr2Le
                            sym =>
                              fsteps
                              tactic =>
                                rw [hrhoV, hbjV] at hLo2 hUb2
                                dsimp only [P_reg2]
                                rw [rangeSum_step (Nat.zero_le _) hjLt]
                                have hpenDef : B.penCoord ⟨j5a.toNat, hjLt⟩ (β ⟨j5a.toNat, hjLt⟩) =
                                    B.lamPos cF * ratPosPart (β cF) +
                                      B.lamNeg cF * ratNegPart (β cF) +
                                      (B.rho cF / 2) * ratSq (β cF) := rfl
                                rw [hpenDef]
                                refine ⟨hr2F, by grind, by grind⟩
            · tactic =>
                have hb0 : β cF = 0 := by
                  by_cases h0 : β cF = 0
                  · exact h0
                  · exfalso
                    have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr (hbjV.symm ▸ h0)
                    have hcf : fcmpLeaf .ne .d (betaWs[j5a.toNat]'(by omega)) 0#64 = false := by
                      assumption
                    rw [h1] at hcf; cases hcf
                have hr0 : (B.rho cF / 2) * ratSq (β cF) = 0 := by rw [hb0]; unfold ratSq; grind
                have huM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) Reg.M_reg_nonneg
                have hpe := Rat.mul_nonneg (by have := Reg.hMρ; grind : 0 ≤ Reg.M_ρ + 1)
                  (Rat.le_of_lt eta64_pos)
                dsimp only [P_reg2]
                rw [rangeSum_step (Nat.zero_le _) hjLt]
                have hpenDef : B.penCoord ⟨j5a.toNat, hjLt⟩ (β ⟨j5a.toNat, hjLt⟩) =
                    B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) +
                      (B.rho cF / 2) * ratSq (β cF) := rfl
                rw [hpenDef]
                have hCast : ((j5a.toNat + 1 : Nat) : Rat) = (j5a.toNat : Rat) + 1 := by grind
                refine ⟨hreg1F, by grind, by grind⟩
            · tactic =>
                have hgrho :=
                  getElem_eq_getD pb.rhoWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
                have hrho0 : B.rho cF = 0 := by
                  by_cases h0 : B.rho cF = 0
                  · exact h0
                  · exfalso
                    have hpos : 0 < f64ValRat (pb.rhoWs[j5a.toNat]'(by omega)) := by
                      rw [hgrho]; have hEq : B.rho cF = P.rho cF := rfl
                      have := B.hrho cF; have := hCj.2.2.2.2.2.1; grind
                    have h1 := (fcmpLeaf_gt_zero_iff (hgrho.symm ▸ hCj.2.2.2.2.1)).mpr hpos
                    have hcf : fcmpLeaf .gt .d (pb.rhoWs[j5a.toNat]'(by omega)) 0#64 = false := by
                      assumption
                    rw [h1] at hcf; cases hcf
                have hr0 : (B.rho cF / 2) * ratSq (β cF) = 0 := by rw [hrho0]; grind
                have huM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) Reg.M_reg_nonneg
                have hpe := Rat.mul_nonneg (by have := Reg.hMρ; grind : 0 ≤ Reg.M_ρ + 1)
                  (Rat.le_of_lt eta64_pos)
                dsimp only [P_reg2]
                rw [rangeSum_step (Nat.zero_le _) hjLt]
                have hpenDef : B.penCoord ⟨j5a.toNat, hjLt⟩ (β ⟨j5a.toNat, hjLt⟩) =
                    B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) +
                      (B.rho cF / 2) * ratSq (β cF) := rfl
                rw [hpenDef]
                have hCast : ((j5a.toNat + 1 : Nat) : Rat) = (j5a.toNat : Rat) + 1 := by grind
                refine ⟨hreg1F, by grind, by grind⟩
        -- Join C: `kd = 0#32`, `gw = 0#64` => both Elitist and SGL branches are dead!
        peel_blocks
        sym =>
          fsteps
          · tactic =>
              have hj1 := bv64_add1_toNat j5a (by omega); rw [hj1]; omega
          · tactic =>
              have hj1 := bv64_add1_toNat j5a (by omega)
              exact ⟨by rw [hj1]; omega, hreg2.1, hj1.symm ▸ hreg2.2.1, hj1.symm ▸ hreg2.2.2⟩
    · -- Exit Loop 5a (`j5a = P.p`): `kd = 0#32, gw = 0#64` => skip block penalties, return `J5`!
      ftactic =>
        have hJ5p : BoxP (∀ j5' regF, f64IsFinite regF = true →
            finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat regF →
            f64ValRat regF ≤ finSum (fun c => B.penCoord c (β c)) +
              (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) →
            J5 (j5', regF, 1#64, ()) m3) := ⟨hJ5⟩
        clear hJ5
        sym =>
          fsteps
          tactic =>
            have hjEq : j5a.toNat = P.p := by omega
            rw [hjEq, rangeSum_full] at hregLo hregUb
            exact hJ5p.unbox j5a regC hregF hregLo hregUb

set_option maxHeartbeats 500000 in
public theorem pu_reg_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 r2_hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hNg0 : P.ng = 0) (hbetaL : betaWs.length = P.p)
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hr2F : f64IsFinite r2_hi = true)
    (hr2Lo : normSq ((P.toBwenProblem loVal hiVal hlo hhi hcurv).res
      (fun c => f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat r2_hi)
    (hr2Ub : f64ValRat r2_hi ≤ normSq ((P.toBwenProblem loVal hiVal hlo hhi hcurv).res
      (fun c => f64ValRat (betaWs.getD c.val 0#64))) +
      (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
      (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      (f64IsFinite pHi = true ∧ B.obj β ≤ f64ValRat pHi ∧
        f64ValRat pHi ≤ B.obj β + Reg.E_primal_hi) →
      Q (true, ()) m') :
    wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) m3 := by
  unfold puRegSub
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (hVal.2.2.1.trans hNg0)
  have hResBd : normSq (B.res β) ≤ Reg.M_fit := by
    unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq Reg.M_r, ite_eq_left Reg.M_r_nonneg]
    exact regime_res_abs_le Reg hBoxFeas i
  have hFitPre := primalComp_fit_final Reg (normSq_nonneg _) hResBd hr2Lo hr2Ub
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  sym =>
    ftactic =>
      refine head_wp_call (vs := (0x3FE0000000000000#64, r2_hi, ())) rfl
        (hMulHi (0x3FE0000000000000#64, r2_hi, ()) m3 _ X ⟨f64IsFinite_half, hr2F,
          by rw [f64ValRat_half]; exact hFitPre.1,
          fun fit_hi hfitF hfitGe hfitLe => ?_⟩)
      rw [f64ValRat_half] at hfitGe hfitLe
      obtain ⟨hFitLo, hFitUb⟩ := hFitPre.2 fit_hi hfitGe hfitLe
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 1#64)
        (fun Jng hJng => by sym => fsteps; tactic => rfl)
        (fun _ (ng, ()) hngEq => ?_)
      peel_blocks; dsimp only at hngEq; subst hngEq
      refine wp_loop_inv_same (ts := [i64, f64, i64])
        (fun (_, reg_hi, g, ()) => (g = 0#64 ∧ reg_hi = 0#64) ∨
          (g = 1#64 ∧ f64IsFinite reg_hi = true ∧
            finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat reg_hi ∧
            f64ValRat reg_hi ≤ finSum (fun c => B.penCoord c (β c)) +
              (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64)))
        (fun (_, _, g, ()) => 1 - g.toNat)
        (fun J5 hJ5 => by sym => fsteps; tactic => exact Or.inl ⟨rfl, rfl⟩)
        (fun J5 (j5, reg_hi, g, ()) hinv5 ih5 => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have h0 : g = 0#64 ∧ reg_hi = 0#64 := by
              rcases hinv5 with h | ⟨rfl, _⟩
              · exact h
              · exfalso
                have hlt : (1#64 : BitVec 64).toNat < (1#64 : BitVec 64).toNat := by assumption
                omega
            rcases h0 with ⟨rfl, rfl⟩
            refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1 = 0#64)
              (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (g0, ()) hg0 => ?_)
            peel_blocks; dsimp only at hg0
            refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.p)
              (fun _ _ => by sym => fsteps; tactic => exact hPp) (fun _ (g1, ()) hg1 => ?_)
            peel_blocks; dsimp only at hg1
            refine wp_join_same_eb (ts := [i32]) (fun xs => xs.1 = 0#32)
              (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (kd, ()) hkd => ?_)
            peel_blocks; dsimp only at hkd
            refine wp_join_same_eb (ts := [f64]) (fun xs => xs.1 = 0#64)
              (fun _ _ => by sym => fsteps; tactic => rfl) (fun _ (gw, ()) hgw => ?_)
            peel_blocks; dsimp only at hgw; subst hkd hgw
            fsplit_wp (pu_grp_inner_comp_wp (Reg := Reg) hAddHi hMulHi hVal hbetaL hBetaFin
              hBoxFeas hm4 hg0 hg1 rfl rfl fun j5' regF hrf hlo' hub' =>
                ih5 (j5', regF, 1#64, ()) Nat.zero_lt_one (Or.inr ⟨rfl, hrf, hlo', hub'⟩))
        · ftactic =>
            have h1 : g = 1#64 ∧ f64IsFinite reg_hi = true ∧
                finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat reg_hi ∧
                f64ValRat reg_hi ≤ finSum (fun c => B.penCoord c (β c)) +
                  (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) := by
              rcases hinv5 with ⟨rfl, _⟩ | h
              · exfalso
                have hnot : ¬((0#64 : BitVec 64).toNat < (1#64 : BitVec 64).toNat) := by assumption
                exact hnot (by decide)
              · exact h
            rcases h1 with ⟨rfl, hregF, hregLo, hregUb⟩
            have hPenBd : ∀ c : Fin P.p, 0 ≤ B.penCoord c (β c) ∧
                B.penCoord c (β c) ≤ Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β :=
              fun c => regime_pen_coord_bd Reg hBoxFeas c
            have hRegNN : 0 ≤ finSum (fun c => B.penCoord c (β c)) :=
              finSum_nonneg fun c => (hPenBd c).1
            have hRegBd : finSum (fun c => B.penCoord c (β c)) ≤ Reg.M_reg := by
              unfold BwenBoxRegime.M_reg; rw [← finSum_const (n := P.p)]
              exact finSum_le fun c => (hPenBd c).2
            have hFitBd : (1 / 2) * normSq (B.res β) ≤ Reg.M_fit := by
              have := normSq_nonneg (B.res β); grind
            have hFin := primalComp_final_P_hi Reg hFitLo hFitBd hFitUb hregLo hRegNN hRegBd hregUb
            refine head_wp_call (vs := (fit_hi, reg_hi, ())) rfl
              (hAddHi (fit_hi, reg_hi, ()) m3 _ X ⟨hfitF, hregF, hFin.1, fun pHi hpF hpGe hpLe =>
                ?_⟩)
            obtain ⟨hObjLo, hObjUb⟩ := hFin.2 pHi hpGe hpLe
            sym =>
              fsteps
              · tactic =>
                  exact hRetTrue rWs3 aWs3 pHi _ hrL3 haL3 (by dsimp only [PuMem]; framecalc)
                    ⟨hpF, hObjLo, hObjUb⟩
              · tactic => exact False.elim (not_iv_is_finite_false hpF (by assumption))


#assert_std3 pu_reg_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalRegComp
