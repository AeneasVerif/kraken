/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.SparsePrimalHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.SparsePrimal`: WP Proof for `l0c1_sparse_primal_upper` (`<= std3`)

Verifies `l0c1_sparse_primal_upper` (`bwen_l0_card_checker.h:319-434`):
- `O(n · k)` sparse primal feasibility (`BoxFeas`, `CardFeas`, optional `MinEffectFeas`, optional
  `CompDisjointFeasNat`) and outward-rounded Rump/Cauchy-Schwarz upper bound `P_hi ≥ P_l0(β)`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.SparsePrimal

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.SparsePrimalHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Sparse-Support Residual, Penalty, & Feasibility Helpers -/

private c0_subexpr! spuLoop3Step3Sub from spuLoop3Sub at
  [body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_group 1, body 0]

private theorem spu_loop3_step3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {probPtr lam0Ptr compPtr certWPtr stPtr absPtr kBV penHi rBV idxBV valBV : BitVec 64}
    {compDB minEffB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct}
    {rWs3 aWs3 tmpB3 : List (BitVec 64)} {R Rrest : Mem 64 → Prop} {m3 : Mem 64}
    {J3 : Cont [i64, f64, i64]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hnM : P.n ≤ bwenMaxDim) (hpM : P.p ≤ l0c1MaxP)
    (hloL : pb.loWs.length = P.p) (hhiL : pb.hiWs.length = P.p)
    (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hMinEffB : minEffB = l0c1HasMinEff st0.flags)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hrLt : rBV.toNat < kBV.toNat) (hr1 : (rBV + 1#64).toNat = rBV.toNat + 1)
    (hIdxLt : idxBV.toNat < P.p)
    (hIdxEq : idxBV = certWs.getD ((st0.curPos + 1#64).toNat + 2 * rBV.toNat) 0#64)
    (hStrictNew : ∀ t : Nat, t < rBV.toNat →
      (certWs.getD ((st0.curPos + 1#64).toNat + 2 * t) 0#64).toNat < idxBV.toNat)
    (hIdxZero : f64ValRat (tmpB3.getD idxBV.toNat 0#64) = 0)
    (hInv3 : SpuLoopInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
      (fun j => if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
      st0.flags (f64ValRat st0.deltaMin) certWs (st0.curPos +
        1#64).toNat rBV.toNat rWs3 aWs3 tmpB3 penHi)
    (hm3Save : Unit → (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
      ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
      cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
      spuStShield stPtr st0 ⋆
      array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
      array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m3)
    (hm3G : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
      spuGuardSh ps pb stPtr absPtr st0 rWs3 aWs3 tmpB3 Rrest ⋆ R) m3)
    (hComp3 : l0c1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m3)
    (hRw3 : ∃ Rw, (array64 certWPtr certWs ⋆ Rw) m3)
    (hErrRet : ∀ (errC : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      Q (false, ()) m')
    (hErrRetG : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        spuGuardSh ps pb stPtr absPtr st0 rWs3 aWs3 tmpB3 Rrest ⋆ R) m' →
      Q (false, ()) m')
    (ih3 : ∀ ys m', kBV.toNat - ys.2.2.1.toNat < kBV.toNat - rBV.toNat →
      (∃ rWs' aWs' tmpB' : List (BitVec 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
          cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
          cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
          cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
          cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
          spuStShield stPtr st0 ⋆
          array64 st0.pWork2n rWs' ⋆ array64 absPtr aWs' ⋆
          array64 st0.pTmpBeta tmpB' ⋆ Rrest ⋆ R) m' ∧
        ys.2.2.1.toNat ≤ kBV.toNat ∧
        SpuLoopInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
          (fun j => if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
          st0.flags (f64ValRat st0.deltaMin) certWs (st0.curPos +
            1#64).toNat ys.2.2.1.toNat rWs' aWs' tmpB' ys.2.1) →
      J3 ys m') :
    wp Γ Q X (spuLoop3Step3Sub probPtr lam0Ptr compPtr certWPtr stPtr (st0.curPos + 1#64)
      ps.n compDB minEffB st0.pWork2n absPtr (J3, ()) penHi rBV idxBV valBV) m3 := by
  unfold spuLoop3Step3Sub
  let pos0 := st0.curPos + 1#64
  let compId : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  let idxF : Fin P.p := ⟨idxBV.toNat, hIdxLt⟩
  have h2kFit' : pos0.toNat + 2 * kBV.toNat ≤ certWs.length := h2kFit
  obtain ⟨Rw3, hRw3'⟩ := hRw3
  -- Step 3: `if (!is_finite(val) || val == 0 || !(lo[idx] <= val && val <= hi[idx])) return false;`
  sym =>
    fstep; ftactic =>
      have hJe2 : J () m3 := by
        apply hJ () m3; sym => fsteps_nogrp; tactic =>
          exact hErrRetG 2#64 _ (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hValF : f64IsFinite valBV = true :=
            (f64IsFinite_iff_expMask valBV).mpr (by assumption)
          have hValNz : f64ValRat valBV ≠ 0 := by
            intro hz
            have heq := (fcmpLeaf_eq_rat_eq hValF f64IsFinite_zero).mpr (by rwa [f64ValRat_zero])
            have hf : fcmpLeaf .eq .d valBV 0#64 = false := by assumption
            rw [heq] at hf; cases hf
          have hBoxIdx : loSat (P.lo idxF) (f64ValRat valBV) ∧
            hiSat (P.hi idxF) (f64ValRat valBV) := by
            have hloEq : pb.loWs[idxBV.toNat]'(by rw [hVal.hloL]; omega) =
              pb.loWs.getD idxBV.toNat 0#64 :=
              getElem_eq_getD pb.loWs 0#64 (by rw [hVal.hloL]; omega) rfl
            have hhiEq : pb.hiWs[idxBV.toNat]'(by rw [hVal.hhiL]; omega) =
              pb.hiWs.getD idxBV.toNat 0#64 :=
              getElem_eq_getD pb.hiWs 0#64 (by rw [hVal.hhiL]; omega) rfl
            refine ⟨loSat_of_fcmp_le (hVal.hloDec idxF) hValF ?_,
              hiSat_of_fcmp_le (hVal.hhiDec idxF) hValF ?_⟩
            · rw [← hloEq]; assumption
            · rw [← hhiEq]; assumption
          -- Step 4: `if (min_eff && !(abs(val) >= delta_min)) return false;`
          refine wp_join_same_eb (ts := [])
            (fun () => l0c1HasMinEff st0.flags = true →
              f64ValRat st0.deltaMin ≤ (f64ValRat valBV).abs)
            (fun Jm hJm => by
              sym =>
                fsteps_nogrp
                · tactic =>
                    intro hmf
                    have hge : fcmpLeaf .ge .d (valBV &&& ivAbsMask) st0.deltaMin = true := by
                      assumption
                    have habsF : f64IsFinite (valBV &&& ivAbsMask) = true := by
                      unfold ivAbsMask; rwa [f64IsFinite_fabs]
                    have hle := (fcmpLeaf_eq_rat_ge habsF (hMinEff hmf).1).mp hge
                    unfold ivAbsMask at hle; rwa [f64ValRat_fabs valBV] at hle
                · tactic => exact hErrRetG 2#64 _ (by framecalc)
                · tactic =>
                    intro hmf
                    have hf : minEffB = false := by assumption
                    rw [hMinEffB, hmf] at hf; cases hf)
            (fun _ () hMeIdx => ?_)
          -- Step 5: `if (comp_d) { scan r0 < r }` → delegate to `spu_scatter_wp`!
          refine wp_join_same_eb (ts := [])
            (fun () => l0c1HasCompDist st0.flags = true → ∀ (t : Nat) (ht : t < rBV.toNat),
              compId ⟨(certWs.getD (pos0.toNat + 2 * t) 0#64).toNat,
                hInv3.2.2.2.2.2.1 t ht⟩ ≠ compId idxF)
            (fun Jc hJc => by
              have hIdxPrevLt := hInv3.2.2.2.2.2.1
              clear hm3Save hRo hVal hErrRet hAddHi hMulHi hMinEff ih3 hStrictNew hIdxZero hValF
                hValNz hBoxIdx hMeIdx
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hcdT : l0c1HasCompDist st0.flags = true := by rw [← hCompD]; assumption
                    obtain ⟨Rc3, hRc3⟩ := hComp3 hcdT
                    have hcompL' := hcompL hcdT
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_loop_inv_same (ts := [i64])
                          (fun (r0BV, ()) => r0BV.toNat ≤ rBV.toNat ∧
                            ∀ (t : Nat) (_ht0 : t < r0BV.toNat) (ht : t < rBV.toNat),
                              compId ⟨(certWs.getD (pos0.toNat + 2 * t) 0#64).toNat,
                                hIdxPrevLt t ht⟩ ≠ compId idxF)
                          (fun (r0BV, ()) => rBV.toNat - r0BV.toNat)
                          (fun Jr0 hJr0 => by sym => fsteps; tactic =>
                            exact ⟨by rw [h0BV]; omega, fun _ ht0 _ => by rw [h0BV] at ht0; omega⟩)
                          (fun Jr0 (r0BV, ()) ⟨hr0Le, hr0Inv⟩ ihc => ?_)
                        by_cases hr0Done : rBV.toNat ≤ r0BV.toNat
                        · sym => fsteps; tactic => exact fun _ t ht => hr0Inv t (by omega) ht
                        · have hr0Lt : r0BV.toNat < rBV.toNat := by omega
                          have hr01 := bv64_add1_toNat r0BV (by unfold l0c1MaxP at hpM; omega)
                          have hPrevLt : (certWs[2 * r0BV.toNat + st0.curPos.toNat +
                            1]'(by
                              dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit';
                              omega)).toNat < compWs.length := by
                            rw [hcompL', getElem_eq_getD certWs 0#64 (j :=
                              pos0.toNat + 2 *
                                r0BV.toNat) (by
                                  dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit';
                                  omega) (by dsimp only [pos0]; rw [hPos1]; omega)]
                            exact hIdxPrevLt r0BV.toNat hr0Lt
                          sym =>
                            fsteps_nogrp
                            · tactic => exact hErrRetG 2#64 _ (by framecalc)
                            · tactic => rw [hr01]; omega
                            · tactic =>
                                refine ⟨by rw [hr01]; omega, fun t ht0 ht => ?_⟩
                                rw [hr01] at ht0
                                by_cases hte : t = r0BV.toNat
                                · subst hte
                                  have hcw0 : certWs[2 * r0BV.toNat + st0.curPos.toNat + 1]'(by
                                    dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit'; omega) =
                                      certWs.getD (pos0.toNat + 2 * r0BV.toNat) 0#64 :=
                                    getElem_eq_getD certWs 0#64
                                      (by
                                        dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit';
                                        omega) (by dsimp only [pos0]; rw [hPos1]; omega)
                                  have hne : compWs[(certWs[2 * r0BV.toNat + st0.curPos.toNat +
                                    1]'(by
                                      dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit';
                                      omega)).toNat]'hPrevLt ≠
                                    compWs[idxBV.toNat]'(by omega) := by assumption
                                  intro hceq; dsimp only [compId] at hceq;
                                  simp only [hcdT, ↓reduceIte] at hceq
                                  apply hne; apply BitVec.eq_of_toNat_eq
                                  have hc1 : compWs[(certWs[2 * r0BV.toNat + st0.curPos.toNat +
                                    1]'(by
                                      dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit';
                                      omega)).toNat]'hPrevLt =
                                      compWs.getD (certWs.getD (pos0.toNat + 2 *
                                        r0BV.toNat) 0#64).toNat 0#64 :=
                                    getElem_eq_getD compWs 0#64 _ (congrArg BitVec.toNat hcw0)
                                  have hc2 : compWs[idxBV.toNat]'(by omega) =
                                    compWs.getD idxBV.toNat 0#64 :=
                                    getElem_eq_getD compWs 0#64 _ rfl
                                  rw [hc1, hc2]; exact hceq
                                · exact hr0Inv t (by omega) ht
                · tactic =>
                    intro hcd
                    have hf : compDB = false := by assumption
                    rw [hCompD, hcd] at hf; cases hf)
            (fun _ () hCdIdx => by
              fsplit_wp (spu_scatter_wp hAddHi hMulHi hRo hVal hPn hnM hpM hlam0L hrLt hr1 hIdxLt
                hIdxEq
                hStrictNew hIdxZero hValF hValNz hBoxIdx hMeIdx hCdIdx hInv3 (hm3Save ()) hErrRet
                  ih3))

private theorem spu_loop3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr absPtr kBV iInit : BitVec 64}
    {compDB minEffB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {rWs aWs tmpB : List (BitVec 64)} {R Rrest : Mem 64 → Prop} {m2 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p)
    (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim) (hp1 : 1 ≤ P.p) (hpM : P.p ≤ l0c1MaxP)
    (_hxL : pb.xWs.length = P.n * P.p) (_hyL : pb.yWs.length = P.n)
    (hlpL : pb.lpWs.length = P.p) (hlnL : pb.lnWs.length = P.p)
    (hrhoL : pb.rhoWs.length = P.p) (hloL : pb.loWs.length = P.p) (hhiL : pb.hiWs.length = P.p)
    (hn1M : P.n ≤ 1048576) (hp16k : P.p ≤ 16384)
    (hPnLt64 : P.n < 2 ^ 64) (_hPpLt64 : P.p < 2 ^ 64) (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (hkLeK : kBV.toNat ≤ st0.cardK.toNat) (hkExact : l0c1HasExactK st0.flags = true →
      kBV.toNat = st0.cardK.toNat)
    (hkLeP : kBV.toNat ≤ P.p)
    (h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hMinEffB : minEffB = l0c1HasMinEff st0.flags)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (_hLam0Ok : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (lam0Ws.getD j.val 0#64))
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hPtSelf : L0C1PtEq st0 st0)
    (hm2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
      cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
      spuStShield stPtr st0 ⋆
      array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
      array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m2)
    (hInv0 : SpuLoopInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
      (fun j => if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
      st0.flags (f64ValRat st0.deltaMin) certWs (st0.curPos + 1#64).toNat 0 rWs aWs tmpB 0#64)
    (hErrRetT : ∀ (errC tlo thi : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      Q (false, ()) m')
    (hPackCells : ∀ (pHi errC tlo thi curP : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' :
      Mem 64),
      rWs.length = P.n →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) pHi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) curP ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with P_hi := pHi, err_code := errC, tmp_lo := tlo, tmp_hi := thi },
                     curPos := curP }
          { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
      sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + 1 + 2 * kBV.toNat ∧
        f64IsFinite st'.cert.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
        let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
        unifiedL0Obj P lam0 β ≤ f64ValRat st'.cert.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (spuLoop3Sub probPtr lam0Ptr compPtr certWPtr stPtr kBV (st0.curPos + 1#64)
      ps.n ps.p compDB minEffB st0.pWork2n absPtr iInit) m2 := by
  unfold spuLoop3Sub
  let pos0 := st0.curPos + 1#64
  let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
  let compId : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  have hErrRet := fun errC => hErrRetT errC st0.cert.tmp_lo st0.cert.tmp_hi
  refine wp_loop_inv (ts := [i64, f64, i64])
    (fun (_, penHi, rBV, ()) m3 =>
      ∃ rWs3 aWs3 tmpB3 : List (BitVec 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                      cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆
                        cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
                      cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
                      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                      cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
                      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
                      spuStShield stPtr st0 ⋆
          array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
          array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m3 ∧
        rBV.toNat ≤ kBV.toNat ∧
        SpuLoopInv P lam0 compId st0.flags (f64ValRat st0.deltaMin)
          certWs pos0.toNat rBV.toNat rWs3 aWs3 tmpB3 penHi)
    (fun (_, _, rBV, ()) _ => kBV.toNat - rBV.toNat)
    (fun J3 hJ3 => by
      sym => fsteps; tactic => exact ⟨rWs, aWs, tmpB, hm2, by omega, hInv0⟩)
    (fun J3 (_iCur, penHi, rBV, ()) m3 ⟨rWs3, aWs3, tmpB3, hm3, hrLe, hInv3⟩ ih3 => ?_)
  -- Lift read-only cert/lam0/comp views onto `m3`!
  have hRo3 := certRo_lift (m := m3)
    (P := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                      cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆
                        cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
                      cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
                      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                      cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
                      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
                      spuStShield stPtr st0 ⋆
          array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
          array64 st0.pTmpBeta tmpB3 ⋆ Rrest)
    (by framecalc) hRo
  obtain ⟨_, hComp3, ⟨Rw3, hRw3⟩⟩ := hRo3
  -- Exit vs body of Loop 3
  by_cases hrDone : kBV.toNat ≤ rBV.toNat
  · -- Exit Loop 3 (`r == k`): Fit tail (`one_m_c_lo`, `inv_1mc_hi`, `iv_dot_and_norm_f64`)!
    clear hRw3 hComp3
    have hrEqK : rBV.toNat = kBV.toNat := by omega
    let βF : RVec P.p := fun j => f64ValRat (tmpB3.getD j.val 0#64)
    have hFeas : L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId βF := by
      refine ⟨hInv3.2.2.2.2.2.2.2.2.2.2.1, ?_,
        hInv3.2.2.2.2.2.2.2.2.2.2.2.1, hInv3.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      unfold l0c1CardMode
      by_cases hex : l0c1HasExactK st0.flags = true
      · simp only [hex, ↓reduceIte, CardFeas]
        rw [hInv3.2.2.2.2.2.2.2.2.2.1, hrEqK]; exact hkExact hex
      · simp only [Bool.eq_false_iff.mpr hex, Bool.false_eq_true, ↓reduceIte, CardFeas]
        rw [hInv3.2.2.2.2.2.2.2.2.2.1, hrEqK]; exact hkLeK
    have hrL3 := hInv3.1; have haL3 := hInv3.2.1; have htbL3 := hInv3.2.2.1
    have hpenFin3 := hInv3.2.2.2.1
    have hBetaFin3 := hInv3.2.2.2.2.1
    have hRowsK : ∀ i : Fin P.n,
        PrimalResRowState (rWs3.getD i.val 0#64) (aWs3.getD i.val 0#64)
          kBV.toNat (P.res βF i) := by
      rw [← hrEqK]; exact hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hPenBd3 : finSum (fun j : Fin P.p =>
        (if βF j = 0 then 0 else lam0 j) + P.penCoord j (βF j)) ≤
        f64ValRat penHi := hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    -- Repack `hm3` for `iv_dot_and_norm_f64` calls
    sym =>
      fstep; fstep
      ftactic =>
        fsplit_wp (spu_post_loop3_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
          hPn hn1 hnM hpM hn1M hp16k hPnLt64 h0BV hclenEq hclen58 hPos1
          hkLeP h2kFit hCs hsbWf hPtSelf hFeas hrL3 haL3 htbL3 hpenFin3
          hBetaFin3 hRowsK hPenBd3 hm3 hErrRetT hPackCells hQ)
  · -- Body of Loop 3 (`r < k`): validate `(idx, val)`, scatter `X_idx`, update `pen_hi`
    have hrLt : rBV.toNat < kBV.toNat := by omega
    have hr1 := bv64_add1_toNat rBV (by unfold l0c1MaxP at hpM; omega)
    have hrL3 := hInv3.1; have haL3 := hInv3.2.1; have htbL3 := hInv3.2.2.1
    have hm3Save : Unit → _ := fun _ => hm3
    have hm3G : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        spuGuardSh ps pb stPtr absPtr st0 rWs3 aWs3 tmpB3 Rrest ⋆ R) m3 := by
      unfold spuGuardSh Shield; exact sep_cast hm3 (by ac_rfl)
    clear hm3
    have hErrRetG : ∀ (errC : BitVec 64) (m' : Mem 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆
          array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
          spuGuardSh ps pb stPtr absPtr st0 rWs3 aWs3 tmpB3 Rrest ⋆ R) m' →
        Q (false, ()) m' := fun errC m' hm' =>
      hErrRet errC rWs3 aWs3 tmpB3 m' hrL3 haL3 htbL3 (by
        unfold spuGuardSh Shield at hm'; exact sep_cast hm' (by ac_rfl))
    -- Step 1: `if (idx >= p) return false;`
    have h2kFit' : pos0.toNat + 2 * kBV.toNat ≤ certWs.length := h2kFit
    let idxBV := certWs.getD (pos0.toNat + 2 * rBV.toNat) 0#64
    let valBV := certWs.getD (pos0.toNat + 2 * rBV.toNat + 1) 0#64
    have hcwIdx : certWs[2 * rBV.toNat + st0.curPos.toNat +
      1]'(by dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit'; omega) = idxBV :=
      getElem_eq_getD certWs 0#64 (by dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit'; omega)
        (by dsimp only [pos0]; rw [hPos1]; omega)
    have hcwVal : certWs[2 * rBV.toNat + st0.curPos.toNat +
      2]'(by dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit'; omega) = valBV :=
      getElem_eq_getD certWs 0#64 (by dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit'; omega)
        (by dsimp only [pos0]; rw [hPos1]; omega)
    sym =>
      fsteps_nogrp
      · tactic => exact hErrRetG 2#64 _ (by framecalc)
      · ftactic =>
          have hIdxLt : idxBV.toNat < P.p := by
            have h : (certWs[2 * rBV.toNat + st0.curPos.toNat + 1]'(by
              dsimp only [pos0] at h2kFit';
              rw [hPos1] at h2kFit'; omega)).toNat < ps.p.toNat := by omega
            rwa [hcwIdx, hPp] at h
          let idxF : Fin P.p := ⟨idxBV.toNat, hIdxLt⟩
          -- Step 2: `if (r > 0 && idx <= cert_w[pos + 2*(r-1)]) return false;`
          refine wp_join_same_eb (ts := [])
            (fun () => ∀ t : Nat, t < rBV.toNat →
              (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat < idxBV.toNat)
            (fun Js hJs => by
              have hStrictPrev := hInv3.2.2.2.2.2.2.1
              clear hm3Save hComp3 hRo hVal hInv3 hErrRet hErrRetT hPackCells hQ hAddHi hSubLo
                hMulHi hDivHi hSqrtHi hDotNorm hCs hMinEff hsbWf hPtSelf
              by_cases hr0 : rBV.toNat = 0
              · sym => fsteps_nogrp; tactic => intro t ht; omega
              · have hrPos : 1 ≤ rBV.toNat := by omega
                obtain ⟨rPrev, hrPrevNat, hrPrevEq⟩ :
                    ∃ rPrev : BitVec 64, rPrev.toNat = rBV.toNat - 1 ∧ rPrev = rBV - 1 :=
                  ⟨rBV - 1, by rw [BitVec.toNat_sub_of_le (by show 1 ≤ rBV.toNat; omega)]; rfl, rfl⟩
                have hrPrevLt : rPrev.toNat < kBV.toNat := by omega
                sym =>
                  fstep; fstep; fstep
                  ftactic =>
                    rw [show (rBV - 1, ()).fst = rPrev from hrPrevEq.symm]
                    clear hrPrevEq
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hErrRetG 2#64 _ (by framecalc)
                      · tactic =>
                          intro t ht
                          have hprevEq : certWs[2 * rPrev.toNat + st0.curPos.toNat +
                            1]'(by dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit'; omega) =
                              certWs.getD (pos0.toNat + 2 * (rBV.toNat - 1)) 0#64 :=
                            getElem_eq_getD certWs 0#64
                              (by dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit'; omega)
                                (by dsimp only [pos0]; rw [hPos1, hrPrevNat]; omega)
                          have hgt : (certWs.getD (pos0.toNat + 2 * (rBV.toNat - 1)) 0#64).toNat <
                            idxBV.toNat := by
                            have h : (certWs[2 * rPrev.toNat + st0.curPos.toNat + 1]'(by
                                dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit'; omega)).toNat <
                              (certWs[2 * rBV.toNat + st0.curPos.toNat + 1]'(by
                                dsimp only [pos0] at h2kFit'; rw [hPos1] at h2kFit'
                                omega)).toNat := by omega
                            rwa [hprevEq, hcwIdx] at h
                          by_cases hlast : t = rBV.toNat - 1
                          · subst hlast; exact hgt
                          · have h1 := hStrictPrev t (rBV.toNat - 1) (by omega) (by omega); omega)
            (fun _ () hStrictNew => ?_)
          have hIdxZero : f64ValRat (tmpB3.getD idxBV.toNat 0#64) = 0 := by
            refine Classical.byContradiction fun hnz => ?_
            obtain ⟨t, ht, hteq⟩ := hInv3.2.2.2.2.2.2.2.1 idxF hnz
            dsimp only [idxF] at hteq
            have := hStrictNew t ht; omega
          rw [hcwIdx, hcwVal]
          fsplit_wp (spu_loop3_step3_wp hAddHi hMulHi hRo hVal hPn hnM hpM hloL hhiL h0BV
            hlam0L hcompL hPos1 h2kFit hCompD hMinEffB hMinEff hrLt hr1 hIdxLt rfl
            hStrictNew hIdxZero hInv3 hm3Save hm3G hComp3 ⟨Rw3, hRw3⟩ hErrRet hErrRetG ih3)

private c0_subexpr! spuLoop2Sub from l0c1_sparse_primal_upper_body at [to_loop 2]

private theorem spu_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr absPtr kBV iInit : BitVec 64}
    {compDB minEffB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {rWs aWs : List (BitVec 64)} {R Rrest : Mem 64 → Prop} {m1 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p)
    (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim) (hp1 : 1 ≤ P.p) (hpM : P.p ≤ l0c1MaxP)
    (hxL : pb.xWs.length = P.n * P.p) (hyL : pb.yWs.length = P.n)
    (hlpL : pb.lpWs.length = P.p) (hlnL : pb.lnWs.length = P.p)
    (hrhoL : pb.rhoWs.length = P.p) (hloL : pb.loWs.length = P.p) (hhiL : pb.hiWs.length = P.p)
    (hn1M : P.n ≤ 1048576) (hp16k : P.p ≤ 16384)
    (hPnLt64 : P.n < 2 ^ 64) (hPpLt64 : P.p < 2 ^ 64) (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (hkLeK : kBV.toNat ≤ st0.cardK.toNat) (hkExact : l0c1HasExactK st0.flags = true →
      kBV.toNat = st0.cardK.toNat)
    (hkLeP : kBV.toNat ≤ P.p)
    (h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hMinEffB : minEffB = l0c1HasMinEff st0.flags)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hLam0Ok : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (lam0Ws.getD j.val 0#64))
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hPtSelf : L0C1PtEq st0 st0)
    (hrL : rWs.length = P.n) (haL : aWs.length = P.n) (htmpL : sb0.tmpBetaWs.length = P.p)
    (hm1 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
      cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
      spuStShield stPtr st0 ⋆
      array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest ⋆ R) m1)
    (hrow0 : ∀ t : Fin P.n,
      PrimalResRowState (rWs.getD t.val 0#64) (aWs.getD t.val 0#64) 0 (P.res (fun _ => 0) t))
    (hErrRetT : ∀ (errC tlo thi : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      Q (false, ()) m')
    (hPackCells : ∀ (pHi errC tlo thi curP : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' :
      Mem 64),
      rWs.length = P.n →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) pHi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) curP ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with P_hi := pHi, err_code := errC, tmp_lo := tlo, tmp_hi := thi },
                     curPos := curP }
          { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
      sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + 1 + 2 * kBV.toNat ∧
        f64IsFinite st'.cert.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
        let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
        unifiedL0Obj P lam0 β ≤ f64ValRat st'.cert.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (spuLoop2Sub probPtr lam0Ptr compPtr certWPtr stPtr kBV (st0.curPos + 1#64)
      ps.n ps.p compDB minEffB st0.pWork2n absPtr iInit) m1 := by
  unfold spuLoop2Sub
  let pos0 := st0.curPos + 1#64
  let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
  let compId : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  refine wp_loop_inv (ts := [i64])
    (fun (jzBV, ()) m2 =>
      ∃ tmpB : List (BitVec 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
          cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
          cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
          cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
          cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
          spuStShield stPtr st0 ⋆
          array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
          array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m2 ∧
        tmpB.length = P.p ∧ jzBV.toNat ≤ P.p ∧
        ∀ j : Fin P.p, j.val < jzBV.toNat → tmpB.getD j.val 0#64 = 0#64)
    (fun (jzBV, ()) _ => P.p - jzBV.toNat)
    (fun J2 hJ2 => by
      sym => fsteps; tactic => exact ⟨sb0.tmpBetaWs, hm1, htmpL, by omega, fun _ hj => by omega⟩)
    (fun J2 (jzBV, ()) m2 ⟨tmpB, hm2, htbL, hjzLe, hzeroInv⟩ ih2 => ?_)
  by_cases hjzDone : P.p ≤ jzBV.toNat
  · have hBeta0Eq : (fun j : Fin P.p => f64ValRat (tmpB.getD j.val 0#64)) = fun _ => 0 :=
      funext fun j => by rw [hzeroInv j (by omega), f64ValRat_zero]
    have hInv0 : SpuLoopInv P lam0 compId st0.flags (f64ValRat st0.deltaMin)
        certWs pos0.toNat 0 rWs aWs tmpB 0#64 := by
      refine ⟨hrL, haL, htbL, f64IsFinite_zero,
        fun j => by rw [hzeroInv j (by omega)]; exact f64IsFinite_zero,
        fun _ ht => by omega, fun _ _ _ ht => by omega,
        fun j hnz => by dsimp only at hnz; rw [hzeroInv j (by omega),
          f64ValRat_zero] at hnz; exact absurd rfl hnz,
        fun _ ht => by omega,
        by rw [hBeta0Eq]; exact supportCount_zero P.p,
        by rw [hBeta0Eq]; exact fun j => hVal.hzero j,
        fun _ => by
          unfold MinEffectFeas; intro j
          exact Or.inl (by dsimp only; rw [hzeroInv j (by omega), f64ValRat_zero]),
        fun _ j₁ _ _ _ => Or.inl (by dsimp only; rw [hzeroInv j₁ (by omega), f64ValRat_zero]),
        fun i => by rw [hBeta0Eq]; exact hrow0 i,
        by rw [hBeta0Eq, l0PenSum_zero, f64ValRat_zero]; exact Rat.le_refl⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        fsplit_wp (spu_loop3_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
          hRo hVal hPn hPp hn1 hnM hp1 hpM hxL hyL hlpL hlnL hrhoL hloL hhiL
          hn1M hp16k hPnLt64 hPpLt64 h0BV hlam0L hcompL hclenEq hclen58 hPos1
          hkLeK hkExact hkLeP h2kFit hCompD hMinEffB hCs hMinEff hLam0Ok
          hsbWf hPtSelf hm2 hInv0 hErrRetT hPackCells hQ)
  · have hjzLt : jzBV.toNat < P.p := by omega
    have hjz1 := bv64_add1_toNat jzBV (by omega)
    sym =>
      fsteps_nogrp
      · tactic => rw [hjz1]; omega
      · tactic =>
          refine ⟨tmpB.set jzBV.toNat 0#64, by framecalc, by simp [htbL],
            by rw [hjz1]; omega, fun j hj => ?_⟩
          rw [hjz1] at hj
          rw [list_set_getD_eq _ _ _ _ _ (by omega)]
          by_cases hje : j.val = jzBV.toNat
          · simp only [hje, ↓reduceIte]
          · simp only [hje, ↓reduceIte]; exact hzeroInv j (by omega)

private c0_subexpr! spuLoop1Sub from l0c1_sparse_primal_upper_body at [to_loop 1]

private def spuHdrGuardSh (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (stPtr : Val i64) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    cell64 (stPtr + 16#64) st0.cert.P_hi ⋆
    cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
    cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
    cell64 (stPtr + 280#64) st0.deltaMin ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    spuStShield stPtr st0 ⋆
    array64 st0.pWork2n (sb0.w2nWs.take ps.n.toNat) ⋆
    array64 (st0.pWork2n + ps.n * 8#64) (sb0.w2nWs.drop ps.n.toNat) ⋆
    array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest)

private theorem spu_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr absPtr kBV : BitVec 64}
    {compDB minEffB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {R Rrest : Mem 64 → Prop} {m' : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p)
    (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim) (hp1 : 1 ≤ P.p) (hpM : P.p ≤ l0c1MaxP)
    (hxL : pb.xWs.length = P.n * P.p) (hyL : pb.yWs.length = P.n)
    (hlpL : pb.lpWs.length = P.p) (hlnL : pb.lnWs.length = P.p)
    (hrhoL : pb.rhoWs.length = P.p) (hloL : pb.loWs.length = P.p) (hhiL : pb.hiWs.length = P.p)
    (hn1M : P.n ≤ 1048576) (hp16k : P.p ≤ 16384)
    (hPnLt64 : P.n < 2 ^ 64) (hPpLt64 : P.p < 2 ^ 64) (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (hkLeK : kBV.toNat ≤ st0.cardK.toNat) (hkExact : l0c1HasExactK st0.flags = true →
      kBV.toNat = st0.cardK.toNat)
    (hkLeP : kBV.toNat ≤ P.p)
    (h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hMinEffB : minEffB = l0c1HasMinEff st0.flags)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hLam0Ok : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (lam0Ws.getD j.val 0#64))
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hPtSelf : L0C1PtEq st0 st0)
    (htakeL : (sb0.w2nWs.take P.n).length = P.n) (hdropL : (sb0.w2nWs.drop P.n).length = P.n)
    (htmpL : sb0.tmpBetaWs.length = P.p)
    (hmL1Init : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆
      array64 st0.pWork2n (sb0.w2nWs.take P.n) ⋆ array64 absPtr (sb0.w2nWs.drop P.n) ⋆
      spuL1Sh ps pb stPtr st0 sb0 Rrest ⋆ R) m')
    (hErrRetT : ∀ (errC tlo' thi' : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo' ⋆ cell64 (stPtr + 48#64) thi' ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      Q (false, ()) m')
    (hPackCells : ∀ (pHi errC tlo thi curP : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' :
      Mem 64),
      rWs.length = P.n →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) pHi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) curP ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with P_hi := pHi, err_code := errC, tmp_lo := tlo, tmp_hi := thi },
                     curPos := curP }
          { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
      sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + 1 + 2 * kBV.toNat ∧
        f64IsFinite st'.cert.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
          (fun j => if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
          (fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)) ∧
        unifiedL0Obj P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
          (fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)) ≤ f64ValRat st'.cert.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (spuLoop1Sub probPtr lam0Ptr compPtr certWPtr stPtr kBV (st0.curPos + 1#64)
      ps.n ps.p compDB minEffB st0.pWork2n absPtr) m' := by
  unfold spuLoop1Sub
  refine wp_loop_inv (ts := [i64])
    (fun (iBV, ()) m1 =>
      ∃ rWs aWs : List (BitVec 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆
          array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
          spuL1Sh ps pb stPtr st0 sb0 Rrest ⋆ R) m1 ∧
        rWs.length = P.n ∧ aWs.length = P.n ∧ iBV.toNat ≤ P.n ∧
        ∀ t : Fin P.n, t.val < iBV.toNat →
          PrimalResRowState (rWs.getD t.val 0#64) (aWs.getD t.val 0#64) 0 (P.y t))
    (fun (iBV, ()) _ => P.n - iBV.toNat)
    (fun J1 hJ1 => by
      sym => fsteps; tactic =>
        exact ⟨sb0.w2nWs.take P.n, sb0.w2nWs.drop P.n, hmL1Init, htakeL, hdropL,
          by omega, fun _ ht => by omega⟩)
    (fun J1 (iBV, ()) m1 ⟨rWs, aWs, hm1, hrL, haL, hiLe, hrowInv⟩ ih1 => ?_)
  by_cases hiDone : P.n ≤ iBV.toNat
  · sym =>
      fstep; fstep
      ftactic =>
        have hm1Full : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
          ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
          cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
          cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
          cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
          cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
          spuStShield stPtr st0 ⋆
          array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
          array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest ⋆ R) m1 := by
          unfold spuL1Sh Shield at hm1; exact sep_cast hm1 (by ac_rfl)
        have hrow0 : ∀ t : Fin P.n,
            PrimalResRowState (rWs.getD t.val 0#64) (aWs.getD t.val 0#64) 0 (P.res (fun _ =>
              0) t) :=
          fun t => by rw [res_zero_vec]; exact hrowInv t (by omega)
        fsplit_wp (spu_loop2_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
          hRo hVal hPn hPp hn1 hnM hp1 hpM hxL hyL hlpL hlnL hrhoL hloL hhiL
          hn1M hp16k hPnLt64 hPpLt64 h0BV hlam0L hcompL hclenEq hclen58 hPos1
          hkLeK hkExact hkLeP h2kFit hCompD hMinEffB hCs hMinEff hLam0Ok
          hsbWf hPtSelf hrL haL htmpL hm1Full hrow0 hErrRetT hPackCells hQ)
  · have hiLt : iBV.toNat < P.n := by omega
    have hi1 := bv64_add1_toNat iBV (by unfold bwenMaxDim at hnM; omega)
    sym =>
      fsteps_nogrp
      · tactic => rw [hi1]; omega
      · tactic =>
          rename_i pkR hpkR _ _ _ pkA hpkA _ hmA
          let yi := pb.yWs[iBV.toNat]'(by rw [hVal.hyL]; omega)
          refine ⟨pkR, pkA, by exact sep_cast hmA (by ac_rfl),
            by rw [hpkR, List.length_set, hrL], by rw [hpkA, List.length_set, haL], by
              rw [hi1]; omega, fun t ht => ?_⟩
          rw [hi1] at ht
          rw [hpkR, hpkA, list_set_getD_eq _ _ _ _ _ (by omega),
            list_set_getD_eq _ _ _ _ _ (by omega)]
          by_cases hti : t.val = iBV.toNat
          · simp only [hti, ↓reduceIte]
            have hyiEq : pb.yWs[iBV.toNat]'(by rw [hVal.hyL]; omega) = pb.yWs.getD t.val 0#64 :=
              getElem_eq_getD pb.yWs 0#64 (by rw [hVal.hyL]; omega) hti.symm
            rw [hyiEq, ← (hVal.hyFin t).2]
            exact primalResRowState_init (pb.yWs.getD t.val 0#64)
          · simp only [hti, ↓reduceIte]; exact hrowInv t (by omega)

public section

theorem l0c1_sparse_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec) :
    ∀ xs m Q X, l0c1SparsePrimalUpperSpec xs m Q X →
      Func.wp Γ l0c1_sparse_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0Ws, compWs, certWs, st0, sb0, R, hm, hRo, hVal, hlam0L, hcompL,
     hclenEq, hclen58, hcurLe, hsbWf, hKLe, hM1, hMM, hCs, hMinEff, hLam0Ok, hQ⟩
  unfold Func.wp l0c1_sparse_primal_upper_body
  let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
  let compId : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  have hPn := hVal.hn; have hPp := hVal.hp
  have hn1 := hVal.hn1; have hnM := hVal.hnM
  have hp1 := hVal.hp1; have hpM := hVal.hpM
  have hxL := hVal.hxL; have hyL := hVal.hyL; have hlpL := hVal.hlpL
  have hlnL := hVal.hlnL; have hrhoL := hVal.hrhoL; have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hn1M : P.n ≤ 1048576 := by unfold bwenMaxDim at hnM; exact hnM
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPnLt64 : P.n < 2 ^ 64 := by omega
  have hPpLt64 : P.p < 2 ^ 64 := by omega
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  -- Unified read-only views from `R`
  have hRoM := certRo_lift (P := L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0)
    (sep_cast hm (by ac_rfl)) hRo
  -- Helper for returning `false` from any `st', rWs, aWs, tmpB`
  have hRetFalse : ∀ (st' : BwenL0C1StateStruct) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr st' { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } ⋆ R) m' →
      Q (false, ()) m' := by
    intro st' rWs aWs tmpB m' hpt hpl hsp htc hlc hmd hrL haL htbL hm'
    refine hQ false st' { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } m'
      hpt hpl hsp htc hlc hmd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ hm'
      (fun h => nomatch h)
    refine ⟨hsbWf.1, hsbWf.2.1, by simp [hrL, haL]; omega, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
      hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htbL⟩
  -- Unpack `work_2n` + `tmp_beta` + shield everything else!
  let Rrest : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs)
  have hPack : ∀ (st' : BwenL0C1StateStruct) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      L0C1PtEq st' st0 → rWs.length = P.n →
      (L0C1ProbMem probPtr ps pb ⋆ BwenL0C1StateMem stPtr st' ⋆
        array64 st0.pWork2n rWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr st' { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } ⋆ R) m' := by
    intro st' rWs aWs tmpB m' hpt hrL hm'
    have haN : ps.n * 8#64 = BitVec.ofNat 64 (8 * P.n) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hPn]
      have h8 : 8 % 2 ^ 64 = 8 := rfl
      rw [h8, Nat.mod_eq_of_lt (by unfold bwenMaxDim at hnM; omega),
        Nat.mod_eq_of_lt (by unfold bwenMaxDim at hnM; omega)]; omega
    rw [haN] at hm'
    have hstE : L0C1StateMem stPtr st' { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } =
        (BwenL0C1StateMem stPtr st' ⋆ array64 st0.pWork2n rWs ⋆
         array64 (st0.pWork2n + BitVec.ofNat 64 (8 * P.n)) aWs ⋆
         array64 st0.pTmpBeta tmpB ⋆ Rrest) := by
      rw [← spu_repack_work2n (st := st') (sb := sb0) hrL]
      rcases hpt with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, _⟩
      dsimp only [Rrest]; unfold Shield
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
    rw [hstE]; exact sep_cast hm' (by ac_rfl)
  have hPtSelf : L0C1PtEq st0 st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Initial unpacked memory (12 compact cells instead of 39-word array!)
  have hPackCells : ∀ (pHi errC tlo thi curP : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' :
    Mem 64),
      rWs.length = P.n →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) pHi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) curP ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with P_hi := pHi, err_code := errC, tmp_lo := tlo, tmp_hi := thi },
                     curPos := curP }
          { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } ⋆ R) m' := by
    intro pHi errC tlo thi curP rWs aWs tmpB m' hrL hm'
    refine hPack _ rWs aWs tmpB m' hPtSelf hrL ?_
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords
    rw [← l0c1StMem_join_spu stPtr st0 pHi errC tlo thi curP]
    unfold spuStCells; framecalc
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
      cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
      spuStShield stPtr st0 ⋆
      array64 st0.pWork2n (sb0.w2nWs.take P.n) ⋆
      array64 (st0.pWork2n + ps.n * 8#64) (sb0.w2nWs.drop P.n) ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest ⋆ R) mem := by
    have haN : ps.n * 8#64 = BitVec.ofNat 64 (8 * P.n) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hPn]
      have h8 : 8 % 2 ^ 64 = 8 := rfl
      rw [h8, Nat.mod_eq_of_lt (by unfold bwenMaxDim at hnM; omega),
        Nat.mod_eq_of_lt (by unfold bwenMaxDim at hnM; omega)]; omega
    rw [haN]; rw [spu_unpack_work2n hsbWf] at hm
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords at hm
    rw [l0c1StMem_split_spu] at hm; unfold spuStCells at hm
    dsimp only [Rrest]; unfold Shield; framecalc using hm
  have htakeL : (sb0.w2nWs.take P.n).length = P.n := by
    rw [List.length_take, hsbWf.2.2.1]; omega
  have hdropL : (sb0.w2nWs.drop P.n).length = P.n := by
    rw [List.length_drop, hsbWf.2.2.1]; omega
  have htmpL : sb0.tmpBetaWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hxL : pb.xWs.length = P.n * P.p := hVal.hxL
  have hyL : pb.yWs.length = P.n := hVal.hyL
  have hlpL : pb.lpWs.length = P.p := hVal.hlpL
  have hlnL : pb.lnWs.length = P.p := hVal.hlnL
  have hrhoL : pb.rhoWs.length = P.p := hVal.hrhoL
  have hloL : pb.loWs.length = P.p := hVal.hloL
  have hhiL : pb.hiWs.length = P.p := hVal.hhiL
  have hErrRetT : ∀ (errC tlo thi : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      Q (false, ()) m' := by
    intro errC tlo thi rWs aWs tmpB m' hrL haL htbL hm'
    exact hRetFalse
      { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
      rWs aWs tmpB m' hPtSelf rfl rfl rfl rfl rfl hrL haL htbL
      (hPackCells st0.cert.P_hi errC tlo thi st0.curPos rWs aWs tmpB m' hrL hm')
  have hErrRet : ∀ (errC : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      Q (false, ()) m' :=
    fun errC => hErrRetT errC st0.cert.tmp_lo st0.cert.tmp_hi
  -- Read-only view of `certWs` directly on `mem`
  obtain ⟨Rw0, hRw0⟩ := hRoM.2.2
  have hLam0M : ∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mem := hRoM.1
  have hCompM : l0c1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mem :=
    hRoM.2.1
  have hmG : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 72#64) st0.pWork2n ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆
      spuHdrGuardSh ps pb stPtr st0 sb0 Rrest ⋆ R) mem := by
    unfold spuHdrGuardSh Shield; rw [hPn]; exact sep_cast hmU (by ac_rfl)
  have hErrG : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 72#64) st0.pWork2n ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆
        spuHdrGuardSh ps pb stPtr st0 sb0 Rrest ⋆ R) m' → Q (false, ()) m' := by
    intro errC m' hm'
    refine hErrRet errC (sb0.w2nWs.take P.n) (sb0.w2nWs.drop P.n) sb0.tmpBetaWs m' htakeL hdropL
      htmpL ?_
    unfold spuHdrGuardSh Shield at hm'; rw [hPn] at hm'; exact sep_cast hm' (by ac_rfl)
  have hmUSave : Unit → _ := fun _ => hmU
  clear hm hmU
  -- Guard `pos >= clen_w`
  by_cases hPosGe : clenW.toNat ≤ st0.curPos.toNat
  · sym => fsteps; tactic => exact hErrG 8#64 _ (by framecalc)
  -- Now `st0.curPos.toNat < clenW.toNat`
  have hPosLt : st0.curPos.toNat < certWs.length := by omega
  have hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
    bv64_add1_toNat st0.curPos (by omega)
  let pos0 := st0.curPos + 1#64
  let kBV := certWs.getD st0.curPos.toNat 0#64
  have hcw0 : certWs[st0.curPos.toNat]'(by omega) = kBV :=
    getElem_eq_getD certWs 0#64 (by omega) rfl
  -- Guard `k > K || k > p || (exact_k && k != K)`: step `J_err2`, then join continuation via
  -- `wp_join_group`!
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJerr2 : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic => exact hErrG 2#64 _ (by framecalc)
    clear hJ
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (ts := [])
        (fun () m' => m' = mem ∧ kBV.toNat ≤ st0.cardK.toNat ∧
          (l0c1HasExactK st0.flags = true → kBV.toNat = st0.cardK.toNat))
        (fun _ () m' ⟨hmEq, hkLeK, hkExact⟩ => by
        subst hmEq
        have hkLeP : kBV.toNat ≤ P.p := by omega
        sym =>
         fsteps_nogrp
         · tactic => exact hErrG 8#64 _ (by framecalc)
         · ftactic =>
            have hmU := hmUSave ()
            clear hmG hErrG hmUSave
            have h2kFit : pos0.toNat + 2 * kBV.toNat ≤ certWs.length := by
              have h : ¬ clenW.toNat < (pos0 + 2#64 * certWs[st0.curPos.toNat]'(by omega)).toNat :=
                by
                have hno : ¬ clenW.toNat < (st0.curPos.toNat + 1 + 2 *
                  (certWs[st0.curPos.toNat]'(by omega)).toNat) % 2 ^ 64 := by omega
                rw [hcw0] at hno ⊢
                have h2k : (2#64 * kBV).toNat = 2 * kBV.toNat := by
                  rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
                  exact Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega)
                rw [BitVec.toNat_add, h2k]; dsimp only [pos0]; rw [hPos1]; exact hno
              have hadd : (pos0 + 2#64 * certWs[st0.curPos.toNat]'(by omega)).toNat = pos0.toNat +
                2 * kBV.toNat := by
                rw [hcw0]
                have h2k : (2#64 * kBV).toNat = 2 * kBV.toNat := by
                  rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
                  exact Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega)
                rw [BitVec.toNat_add, h2k]; dsimp only [pos0]; rw [hPos1]
                exact Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega)
              omega
            -- Loop 1 (`i < n`): init `r_hat[i] = y[i]`, `abs_hat[i] = iv_abs(y[i])`
            have hmL1Init : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆
                array64 st0.pWork2n (sb0.w2nWs.take P.n) ⋆
                  array64 (st0.pWork2n + ps.n * 8#64) (sb0.w2nWs.drop P.n) ⋆
                spuL1Sh ps pb stPtr st0 sb0 Rrest ⋆ R) m' := by
              unfold spuL1Sh Shield; exact sep_cast hmU (by ac_rfl)
            clear hmU hRw0
            have h8eq : (8#64 : BitVec 64) = 8 := rfl
            rw [h8eq] at hmL1Init hPackCells hErrRetT hErrRet
            have hCompDEq : (st0.flags &&& 2#64 != 0#64) = l0c1HasCompDist st0.flags := rfl
            have hMinEffEq : (st0.flags &&& 4#64 != 0#64) = l0c1HasMinEff st0.flags := rfl
            generalize habsPtr : st0.pWork2n + ps.n * 8 =
              absPtr at hmL1Init hPackCells hErrRetT hErrRet ⊢
            rw [hcw0]
            have hQSpu : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
                L0C1PtEq st' st0 →
                st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
                st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
                sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
                sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
                sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
                sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
                sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
                sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
                sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
                L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
                (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
                (ok = true →
                  st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
                  st'.curPos.toNat = st0.curPos.toNat + 1 + 2 * kBV.toNat ∧
                  f64IsFinite st'.cert.P_hi = true ∧
                  (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
                  let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
                  let compId : Fin P.p → Nat := fun j =>
                    if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
                  let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
                  L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
                  unifiedL0Obj P lam0 β ≤ f64ValRat st'.cert.P_hi) →
                Q (ok, ()) m' := by
              intro ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
                h18 h19 h20 hwf hm' hok
              refine hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
                h18 h19 h20 hwf hm' fun ht => ?_
              obtain ⟨c1, c2, cEq, c3, c4, c5, c6⟩ := hok ht
              refine ⟨c1, c2, ?_, c3, c4, c5, c6⟩
              unfold l0c1OpBodyWords; simp only [↓reduceIte]
              dsimp only [kBV] at cEq; omega
            fsplit_wp (spu_loop1_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
              hRo hVal hPn hPp hn1 hnM hp1 hpM hxL hyL hlpL hlnL hrhoL hloL hhiL
              hn1M hp16k hPnLt64 hPpLt64 h0BV hlam0L hcompL hclenEq hclen58 hPos1
              hkLeK hkExact hkLeP h2kFit hCompDEq hMinEffEq hCs hMinEff hLam0Ok hsbWf hPtSelf
              htakeL hdropL htmpL hmL1Init hErrRetT hPackCells hQSpu))
        (fun Jg hJg => by
          sym =>
            fsteps
            all_goals tactic =>
              have hkLeK : kBV.toNat ≤ st0.cardK.toNat := by
                have h : ¬ st0.cardK.toNat < (certWs[st0.curPos.toNat]'(by omega)).toNat := by
                  assumption
                rw [hcw0] at h; omega
              refine ⟨rfl, hkLeK, fun hex => ?_⟩
              first
              | (have h0 : (st0.flags &&& 1#64) = 0#64 := by assumption
                 exfalso; unfold l0c1HasExactK l0c1FlagExactK at hex; simp [h0] at hex)
              | (have hf : ((st0.flags &&& 1#64) != 0#64) = false := by assumption
                 exfalso; unfold l0c1HasExactK l0c1FlagExactK at hex; rw [hf] at hex; cases hex)
              | (have heq : certWs[st0.curPos.toNat]'(by omega) = st0.cardK := by assumption
                 rw [getElem_eq_getD certWs 0#64 (by omega) rfl] at heq;
                 exact congrArg BitVec.toNat heq))

end

#assert_std3 l0c1_sparse_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.SparsePrimal
