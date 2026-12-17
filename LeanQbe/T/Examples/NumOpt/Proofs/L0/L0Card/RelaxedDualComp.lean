/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedDualMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualMathComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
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
# `NumOpt.Proofs.L0Card.RelaxedDualComp`: Support-`K` & `ρ = 0` Dual Completeness WP (`<= std3`)

Proves CR-3 support-`K` & `ρ = 0` Pure-BSS completeness contracts (`<= std3`, zero `sorry`,
zero `maxHeartbeats`, zero legacy tactics) for:
1. `bwen_l0_card_compute_conj_k_comp_wp` (`bwenL0CardComputeConjKCompSpec`, using
   `bwenCoordConjHiPGenCompSpec` — works at BOTH `ρ > 0` AND `ρ = 0` Pure BSS!).
2. `bwen_l0_card_node_dual_lower_k_comp_wp` (`bwenL0CardNodeDualLowerKCompSpec`, `u = 0, k1 ≤ K`,
   `l0CardDualFpErrK` — ZERO ambient `p`, works at `ρ = 0` Pure BSS!).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedDualComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedDualMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 2. `bwen_l0_card_compute_conj_k_comp_wp` (`<= std3`, Support-`K` & `ρ = 0`) -/

public theorem bwen_l0_card_compute_conj_k_comp_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec) :
    ∀ xs m Q X, bwenL0CardComputeConjKCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_compute_conj_body xs m Q X := by
  rintro ⟨probPtr, assignPtr, thetaPtr, cjPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, K,
      thetaWs, cjWs, assignBs, out0, R, hm, hVal, hl0, hRhoSep, hKp, hassLen, _hassLt,
      hthetaLen, hcjLen, hThetaBd, hQ⟩
  unfold Func.wp bwen_l0_card_compute_conj_body
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let assign := decodeAssign P.p assignBs
  let M_rh := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β
  let M_v := l0CardDualMvK P.n K Rg.M_X Rg.M_y Rg.M_β
  let δ_v := l0CardDualDvK P.n K Rg.M_X Rg.M_y Rg.M_β
  let δ_c := l0CardDualConjDeltaK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hthLenPs : thetaWs.length = ps.n.toNat := by omega
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMrNN : 0 ≤ M_rh := l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hMvBds := l0CardDualMvK_pow2_bounds Rg hPpMax hKp
  have hDotBd : (P.n : Rat) * Rg.M_X * M_rh ≤ pow2Z 870 :=
    Rat.le_trans hMvBds.2.1 (pow2Z_le_of_le (by omega))
  have hmUnf :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
          ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 thetaPtr thetaWs ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
          out0.tmp_lo, out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
        (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
         array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
         array64 ps.pHi pb.hiWs ⋆
         (if ps.nGroups = 0#64 then emp
          else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
               array (t := i32) ps.pGroupKind pb.gKindWs ⋆
               array64 ps.pGroupW pb.gWws) ⋆
         array (t := i8) assignPtr assignBs ⋆ array64 cjPtr cjWs ⋆ R)) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
    exact sep_cast hm (by sep_perm)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64]) (fun (i, ()) => i.toNat ≤ P.n)
        (fun (i, ()) => P.n - i.toNat)
        (fun Jt hJt => by sym => fsteps; tactic => exact Nat.zero_le _)
        (fun Jt (i, ()) hiLe ihT => ?_)
      sym =>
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
            have htE := getElem_eq_getD thetaWs 0#64 (show i.toNat < thetaWs.length by omega) rfl
            exact absurd (by assumption)
              ((f64IsFinite_iff_expMask _).mp (htE ▸ (hThetaBd ⟨i.toNat, hiLt⟩).1))
        · ftactic =>
            have hm : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                array64 thetaPtr thetaWs ⋆ array64 cjPtr cjWs ⋆
                BwenCertOutMem outPtr out0 ⋆ R) mem := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
                BwenCertOutStruct.toWords
              exact sep_cast hmUnf (by sep_perm)
            clear hmUnf
            refine wp_loop_inv (ts := [i64])
              (fun (j, ()) mL =>
                ∃ (cjCur : List (BitVec 64)) (outL : BwenCertOutStruct),
                  (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                    array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆
                    BwenCertOutMem outPtr outL ⋆ R) mL ∧
                  j.toNat ≤ P.p ∧ cjCur.length = P.p ∧
                  ∀ k : Fin P.p, k.val < j.toNat → assign k ≠ .fixed0 →
                    f64IsFinite (cjCur.getD k.val 0#64) = true ∧
                    (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                      P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cjCur.getD k.val 0#64)) ∧
                    B.conjCoord k (B.xtVec θ k) ≤ f64ValRat (cjCur.getD k.val 0#64) ∧
                    f64ValRat (cjCur.getD k.val 0#64) ≤ B.conjCoord k (B.xtVec θ k) + δ_c)
              (fun (j, ()) _ => P.p - j.toNat)
              (fun J2 hJ2 => by
                sym => fsteps; tactic => exact ⟨cjWs, out0, hm, Nat.zero_le _, hcjLen,
                  fun _ h => by simp at h⟩)
              (fun J2 (j, ()) mL ⟨cjCur, outL, hmL, hjLe, hcjCurL, hBounds⟩ ih2 => ?_)
            have hmExp :
                (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                  array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
                  array64 cjPtr cjCur ⋆
                  array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo,
                    outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
                  (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
                   array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                   array64 ps.pHi pb.hiWs ⋆
                   (if ps.nGroups = 0#64 then emp
                    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                         array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                         array64 ps.pGroupW pb.gWws) ⋆ R)) mL := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
                BwenCertOutStruct.toWords at hmL
              exact sep_cast hmL (by sep_perm)
            clear hmL
            sym =>
              fsteps_nogrp
              · fstep
                ftactic =>
                  have hjLt : j.toNat < P.p := by omega
                  have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
                  have hassJ :=
                    getElem_eq_getD assignBs 0#8 (show j.toNat < assignBs.length by omega) rfl
                  have hJnext : ∀ (cjN : List (BitVec 64)) (outN : BwenCertOutStruct) (mN : Mem 64),
                      cjN.length = P.p →
                      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                        array64 thetaPtr thetaWs ⋆ array64 cjPtr cjN ⋆
                        BwenCertOutMem outPtr outN ⋆ R) mN →
                      (∀ k : Fin P.p, k.val < j.toNat + 1 → assign k ≠ .fixed0 →
                        f64IsFinite (cjN.getD k.val 0#64) = true ∧
                        (∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                          P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cjN.getD k.val 0#64)) ∧
                        B.conjCoord k (B.xtVec θ k) ≤ f64ValRat (cjN.getD k.val 0#64) ∧
                        f64ValRat (cjN.getD k.val 0#64) ≤ B.conjCoord k (B.xtVec θ k) + δ_c) →
                      True ∧ J () mN := by
                    intro cjN outN mN hL hmN hBN; refine ⟨trivial, hJ () mN ?_⟩; clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hj1]; omega
                      · tactic => rw [hj1]; exact ⟨cjN, outN, hmN, by omega, hL, hBN⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hf0 : assignBs[j.toNat]'(by omega) = 1#8 :=
                          (bv8_zext32_eq_iff _ 1 (by decide)).mp (by assumption)
                        refine (hJnext (cjCur.set j.toNat 0#64) outL _ (by simp [hcjCurL]) ?_
                          fun k hk hne => ?_).2
                        · unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
                            BwenCertOutStruct.toWords
                          framecalc
                        · by_cases hkj : k.val = j.toNat
                          · exfalso; have hkf : k = jF := Fin.ext hkj; subst hkf; apply hne
                            dsimp only [assign, decodeAssign, jF]; rw [← hassJ, hf0]; rfl
                          · rw [getD_set_ne cjCur j.toNat k.val 0#64 0#64 hkj]
                            exact hBounds k (by omega) hne
                    · ftactic =>
                        have hmL : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                            array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆
                            BwenCertOutMem outPtr outL ⋆ R) mL := by
                          unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
                            BwenCertOutStruct.toWords
                          exact sep_cast hmExp (by sep_perm)
                        clear hmExp
                        let colJ := (pb.xWs.drop (j.toNat * P.n)).take P.n
                        have hColLen : colJ.length = P.n := col_take_len hXLen hjLt
                        have hDotPre :
                            (cell64 (outPtr + 32#64) outL.tmp_lo ⋆
                              cell64 (outPtr + 40#64) outL.tmp_hi ⋆
                              (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                               array64 (outPtr + 48#64) [outL.certified, outL.screenedCount,
                                 outL.errCode] ⋆
                               ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                               array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R)) mL := by
                          rw [LeafDualMathComp.bwenCertOutMem_split_tmp] at hmL
                          exact sep_cast hmL (by sep_perm)
                        have hDotRead : ∀ mR,
                            (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi] ⋆
                             array64 (outPtr + 48#64) [outL.certified, outL.screenedCount,
                               outL.errCode] ⋆
                             ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                             array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R) mR →
                            (∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) colJ ⋆ Ra) mR) ∧
                            (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := by
                          intro mR hmR
                          refine ⟨?_, ⟨_, sep_cast hmR (by sep_perm)⟩⟩
                          have hjn_le : j.toNat * P.n ≤ pb.xWs.length := by
                            rw [hXLen, Nat.mul_comm]
                            exact Nat.mul_le_mul_left P.n (Nat.le_of_lt hjLt)
                          have haddr : ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) =
                              ps.pX + j * ps.n * 8#64 := by
                            congr 1; apply BitVec.eq_of_toNat_eq
                            unfold bwenMaxDim at hPnMax; unfold l0CardMaxP at hPpMax
                            have hjn_lt : j.toNat * P.n < 2 ^ 35 := by
                              have := Nat.mul_le_mul (by omega : j.toNat ≤ 16384) hPnMax; omega
                            simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hPn]
                            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                              Nat.mod_eq_of_lt (by omega)]
                            omega
                          have hdropGe : P.n ≤ (pb.xWs.drop (j.toNat * P.n)).length := by
                            rw [List.length_drop, hXLen]
                            have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n :=
                              Nat.mul_le_mul_right P.n hjLt
                            rw [Nat.succ_mul, Nat.mul_comm P.p P.n] at h1; omega
                          unfold ProbMem BwenProbMem BwenProbStruct.toWords at hmR
                          rw [array64_split_at ps.pX pb.xWs (j.toNat * P.n) hjn_le,
                            array64_split_at (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)))
                              (pb.xWs.drop (j.toNat * P.n)) P.n hdropGe, haddr] at hmR
                          exact ⟨_, sep_cast hmR (by sep_perm)⟩
                        have hDotEl : ∀ i : Fin ps.n.toNat,
                            f64IsFinite (colJ.getD i.val 0#64) = true ∧
                            (f64ValRat (colJ.getD i.val 0#64)).abs ≤ Rg.M_X ∧
                            f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
                            (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ M_rh := fun i => by
                          have hiLt : i.val < P.n := by omega
                          have hcg : colJ.getD i.val 0#64 =
                              pb.xWs.getD (j.toNat * P.n + i.val) 0#64 := by
                            dsimp only [colJ]
                            simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
                              List.getElem?_drop, hiLt, ↓reduceIte]
                          rw [hcg]
                          have ⟨hxF, hxV⟩ := hXVal ⟨i.val, hiLt⟩ jF
                          exact ⟨hxF, by rw [hxV]; exact Rg.hX ⟨i.val, hiLt⟩ jF,
                            (hThetaBd ⟨i.val, hiLt⟩).1, (hThetaBd ⟨i.val, hiLt⟩).2⟩
                        refine head_wp_call
                          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64,
                            outPtr + 40#64, ())) rfl
                          (hDot (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64,
                            outPtr + 40#64, ()) mL _ X
                            ⟨colJ, thetaWs, outL.tmp_lo, outL.tmp_hi, _, Rg.M_X, M_rh,
                              hDotPre, hDotRead, by rw [hPn]; exact hColLen,
                              by rw [hPn]; exact hthetaLen, by rw [hPn]; exact P.hn.1,
                              by rw [hPn]; exact P.hn.2, Rg.hMX, hMrNN,
                              by rw [hPn]; exact hDotBd, hDotEl,
                              fun lo' hi' m1 hm1 hlo'F hhi'F hlo'Lo hlo'Hi hhi'Lo hhi'Hi => ?_⟩)
                        have hDotEq := dot_col_eq_xtVec (P := P) (thetaWs := thetaWs) (j := jF)
                          hPn (fun i => (hXVal i jF).2)
                        rw [hDotEq] at hlo'Lo hlo'Hi hhi'Lo hhi'Hi
                        rw [hPn] at hlo'Lo hhi'Hi
                        have hvAbs : (P.xtVec θ jF).abs ≤ M_v := by
                          unfold UnifiedProb.xtVec UnifiedProb.col dot
                          have h1 := finSum_abs_le_l1 (fun i : Fin P.n => P.X i jF * θ i)
                          unfold l1Norm at h1
                          have h2 : finSum (fun i : Fin P.n => (P.X i jF * θ i).abs) ≤
                              finSum (fun _ : Fin P.n => Rg.M_X * M_rh) :=
                            finSum_le fun i => by
                              rw [rat_abs_mul]
                              exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
                                (Rg.hX i jF) (hThetaBd i).2
                          rw [finSum_const] at h2; dsimp only [M_v, M_rh]; unfold l0CardDualMvK
                          grind
                        have hWidth : f64ValRat hi' - f64ValRat lo' ≤ 2 * δ_v := by
                          dsimp only [δ_v]; unfold l0CardDualDvK l0CardDualMvK; grind
                        let out1 : BwenCertOutStruct := { outL with tmp_lo := lo', tmp_hi := hi' }
                        have hm1Pack : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                            array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆
                            BwenCertOutMem outPtr out1 ⋆ R) m1 := by
                          rw [LeafDualMathComp.bwenCertOutMem_split_tmp]; dsimp only [out1]
                          exact sep_cast hm1 (by sep_perm)
                        have hm1Exp : (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi,
                            out1.rad_hi, out1.tmp_lo, out1.tmp_hi, out1.certified,
                            out1.screenedCount, out1.errCode] ⋆
                            (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                             array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆ R)) m1 := by
                          unfold BwenCertOutMem BwenCertOutStruct.toWords at hm1Pack
                          exact sep_cast hm1Pack (by sep_perm)
                        clear hm1 hm1Pack
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hm1Pack : (ProbMem probPtr ps pb ⋆
                                array (t := i8) assignPtr assignBs ⋆
                                array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆
                                BwenCertOutMem outPtr out1 ⋆ R) m1 := by
                              unfold BwenCertOutMem BwenCertOutStruct.toWords
                              exact sep_cast hm1Exp (by sep_perm)
                            clear hm1Exp
                            refine head_wp_call (vs := (probPtr, j, lo', hi', ())) rfl
                              (hCoord (probPtr, j, lo', hi', ()) m1 _ X
                                ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Rg, hjLt, P.xtVec θ jF,
                                  M_v, δ_v, _, sep_cast hm1Pack (by sep_perm), hVal, hRhoSep,
                                  hMvBds.1, hMvBds.2.1, hMvBds.2.2.1, hMvBds.2.2.2,
                                  hlo'F, hhi'F, hvAbs, hlo'Hi, hhi'Lo, hWidth,
                                  fun cjW hcjF hcjSound hcjLo hcjHi => ?_⟩)
                            have hNotBad := (f64IsFinite_iff_expMask cjW).mp hcjF
                            have hm1Store : (array64 cjPtr cjCur ⋆
                                (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                                 array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out1 ⋆ R)) m1 :=
                              sep_cast hm1Pack (by sep_perm)
                            clear hm1Pack
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                refine (hJnext (cjCur.set j.toNat cjW) out1 _ (by simp [hcjCurL])
                                  (by framecalc) fun k hk hne => ?_).2
                                by_cases hkj : k.val = j.toNat
                                · have hkf : k = jF := Fin.ext hkj; subst hkf
                                  rw [getD_set_self cjCur j.toNat cjW 0#64 (by omega)]
                                  exact ⟨hcjF, fun z hzl hzh => hcjSound (P.xtVec θ jF) z hlo'Hi
                                    hhi'Lo hzl hzh, hcjLo, hcjHi⟩
                                · rw [getD_set_ne cjCur j.toNat k.val cjW 0#64 hkj]
                                  exact hBounds k (by omega) hne
              · tactic =>
                  have hjEq : j.toNat = P.p := by omega
                  have hmL : (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
                      array64 thetaPtr thetaWs ⋆ array64 cjPtr cjCur ⋆
                      BwenCertOutMem outPtr outL ⋆ R) mL := by
                    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
                      BwenCertOutStruct.toWords
                    exact sep_cast hmExp (by sep_perm)
                  exact hQ cjCur outL mL hcjCurL hmL
                    (fun k hk => ⟨(hBounds k (by omega) hk).1, (hBounds k (by omega) hk).2.1⟩)
                    (fun k hk => (hBounds k (by omega) hk).2.2)

/-! ## 3. `bwen_l0_card_node_dual_lower_k_comp_wp` (`<= std3`, `u = 0`, `k1 ≤ K`, `ρ = 0`) -/

private theorem leaf_conjCoord_abs_le_cj1 {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (a : Fin p → NodeState) {θ : RVec n}
    (hθ : ∀ i : Fin n, (θ i).abs ≤ l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β) (c : Fin p) :
    ((leafBwenProb P a).conjCoord c ((leafBwenProb P a).xtVec θ c)).abs ≤
      Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) + Rg.M_ρ * ratSq Rg.M_β := by
  let B_a := leafBwenProb P a; let R_a := leafRegimeOf P Rg a
  obtain ⟨z, hzBox, hzEq⟩ := B_a.conjCoord_attained c (B_a.xtVec θ c)
  have hzAbs : z.abs ≤ R_a.M_β := by
    have ⟨hl, hh⟩ := R_a.hbox c; rw [rat_abs_le_iff] at hl hh ⊢
    have h1 : B_a.lo c ≤ z := hzBox.1; have h2 : z ≤ B_a.hi c := hzBox.2; grind
  have hvAbs : (B_a.xtVec θ c).abs ≤ l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β := by
    unfold BwenProblem.xtVec BwenProblem.col dot l0CardDualMvK
    refine Rat.le_trans (finSum_abs_le_l1 _) ?_; unfold l1Norm
    have h1 := finSum_le (f := fun i : Fin n => (B_a.X i c * θ i).abs)
      (g := fun _ : Fin n => Rg.M_X * l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β) fun i => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i c) (hθ i)
    rw [finSum_const] at h1; grind
  have hpenNN : 0 ≤ B_a.penCoord c z := by
    unfold BwenProblem.penCoord
    have := Rat.mul_nonneg (R_a.hlamNN c).1 (rat_posPart_nonneg z)
    have := Rat.mul_nonneg (R_a.hlamNN c).2 (rat_negPart_nonneg z)
    have :=
      Rat.mul_nonneg (rat_div_nonneg (B_a.hrho c) (by decide : (0 : Rat) < 2)) (ratSq_nonneg z)
    grind
  have hpenUb : B_a.penCoord c z ≤ Rg.M_lam * Rg.M_β + Rg.M_ρ * ratSq Rg.M_β := by
    unfold BwenProblem.penCoord ratPosPart ratNegPart
    have hl1 : B_a.lamPos c * (if 0 ≤ z then z else 0) +
        B_a.lamNeg c * (if z ≤ 0 then -z else 0) ≤ Rg.M_lam * Rg.M_β := by
      have hab := rat_abs_le_iff.mp hzAbs
      dsimp only [R_a, leafRegimeOf] at hab
      by_cases h0 : 0 ≤ z
      · have hm := rat_mul_le_mul (R_a.hlamNN c).1 h0 (R_a.hlam c).1 hab.2
        by_cases hle0 : z ≤ 0
        · have hz0 : z = 0 := by grind
          have := Rat.mul_nonneg Rg.hMlam Rg.hMβ; rw [hz0]; grind
        · simp only [h0, hle0, ↓reduceIte]; dsimp only [R_a, leafRegimeOf] at hm; grind
      · have hle0 : z ≤ 0 := by grind
        have hm :=
          rat_mul_le_mul (R_a.hlamNN c).2 (by grind : 0 ≤ -z) (R_a.hlam c).2 (by grind : -z ≤
            Rg.M_β)
        simp only [h0, hle0, ↓reduceIte]; dsimp only [R_a, leafRegimeOf] at hm; grind
    have hr1 : (B_a.rho c / 2) * ratSq z ≤ Rg.M_ρ * ratSq Rg.M_β := by
      have hsq : ratSq z ≤ ratSq Rg.M_β := rat_sq_le_sq_of_abs_le (a := z) (b := Rg.M_β)
        (by rw [rat_abs_eq Rg.M_β]; simp only [Rg.hMβ, ↓reduceIte]; exact hzAbs)
      have hm := rat_mul_le_mul (B_a.hrho c) (ratSq_nonneg z) (Rg.hrhoHi c) hsq
      have := Rat.mul_nonneg (B_a.hrho c) (ratSq_nonneg z); grind
    grind
  have hlinUb : (B_a.xtVec θ c * z).abs ≤ Rg.M_β * l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β := by
    rw [rat_abs_mul]
    have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hvAbs hzAbs
    dsimp only [R_a, leafRegimeOf] at hm; grind
  have htri := rat_abs_add_le (B_a.xtVec θ c * z) (-B_a.penCoord c z)
  rw [rat_abs_neg, rat_abs_eq (B_a.penCoord c z)] at htri
  simp only [hpenNN, ↓reduceIte] at htri
  rw [hzEq, show B_a.xtVec θ c * z - B_a.penCoord c z = B_a.xtVec θ c * z +
    -B_a.penCoord c z by grind]
  grind

public theorem bwen_l0_card_node_dual_lower_k_comp_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoCompSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64CompSpec) :
    ∀ xs m Q X, bwenL0CardNodeDualLowerKCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_node_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, kBV, muBit, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
      lam0Ws, thetaWs, cjWs, curBs, st0, R, hm, hVal, hMl0NN, hMl0200, hMl0Bd, hmu0,
      hlamLen, hthetaLen, hcjLen, hcurLen, _hcurLt, hkLe, hlamVal, hThetaBd,
      hLeaf, hk1LeK, hConj, hConjTight, hQ⟩
  subst hmu0
  let a := decodeAssign P.p curBs
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let fFl : Fin P.p → Rat := fun k => if a k = .fixed1 then lam0 k else 0
  let M_rh := l0LeafMrHatK kBV.toNat Rg.M_y Rg.M_X Rg.M_β
  let cj1 := Rg.M_β * (l0CardDualMvK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
    Rg.M_ρ * ratSq Rg.M_β
  let M_cj := (kBV.toNat : Rat) * cj1
  let δ_c := l0CardDualConjDeltaK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hMrNN : 0 ≤ M_rh := l0LeafMrHatK_nonneg kBV.toNat Rg.hMy Rg.hMX Rg.hMβ
  have hEnv := dualK_pow2_envelopes Rg hPpMax hkLe hMl0NN hMl0200
  have hMr416 : M_rh ≤ pow2Z 416 := hEnv.1
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := hEnv.2.2.2.2.2.2.2.2.1
  have hDotYBd : (P.n : Rat) * Rg.M_y * M_rh ≤ pow2Z 870 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMy hn20 Rg.hNoOverflow.2.1 (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMy) hMrNN h1 hMr416 (c := 870)
      (by omega)
  have hNormBd : (P.n : Rat) * ratSq M_rh ≤ pow2Z 870 := by
    have hsq : ratSq M_rh ≤ pow2Z 832 := by
      unfold ratSq; exact pow2Z_mul_le hMrNN hMrNN hMr416 hMr416 (c := 832) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg M_rh) hn20 hsq (c := 870) (by omega)
  have hcj1NN : 0 ≤ cj1 :=
    Rat.add_nonneg
      (Rat.mul_nonneg Rg.hMβ (Rat.add_nonneg (l0CardDualMvK_pow2_bounds Rg hPpMax hkLe).1 Rg.hMlam))
      (Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β))
  have hfFlNN : ∀ k : Fin P.p, 0 ≤ fFl k := fun k => by
    dsimp only [fFl]; split; exact (hl0.2.2.2 k).2.2; exact Rat.le_refl
  have hFlNN : 0 ≤ finSum fFl := finSum_nonneg hfFlNN
  have hFlUb : finSum fFl ≤ (kBV.toNat : Rat) * M_lam0 := by
    have h1 : finSum fFl ≤ finSum (fun k : Fin P.p => if a k == .fixed1 then M_lam0 else 0) :=
      finSum_le fun k => by
        dsimp only [fFl]; cases ha : a k with
        | fixed1 => simp only [beq_self_eq_true, ↓reduceIte]; exact hMl0Bd k
        | fixed0 => simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]; exact Rat.le_refl
        | undec => exact absurd ha (hLeaf k)
    rw [finSum_ite_bool_const] at h1
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr hk1LeK) hMl0NN)
  have hCjAbs : (finSum (fun c => B_a.conjCoord c (B_a.xtVec θ c))).abs ≤
      (kBV.toNat : Rat) * cj1 := by
    have h1 := finSum_abs_le_l1 (fun c : Fin P.p => B_a.conjCoord c (B_a.xtVec θ c))
    unfold l1Norm at h1
    have h2 : finSum (fun c => (B_a.conjCoord c (B_a.xtVec θ c)).abs) ≤
        finSum (fun c : Fin P.p => if a c == .fixed1 then cj1 else 0) :=
      finSum_le fun c => by
        cases ha : a c with
        | undec => exact absurd ha (hLeaf c)
        | fixed0 =>
          have h0 : B_a.conjCoord c (B_a.xtVec θ c) = 0 := by
            rw [leaf_conjCoord_eq Pl0 a c]; simp [ha]
          rw [h0, show (0 : Rat).abs = 0 by decide]
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          exact leaf_conjCoord_abs_le_cj1 (P := Pl0) Rg a (fun i => (hThetaBd i).2) c
    rw [finSum_ite_bool_const] at h2
    exact Rat.le_trans (Rat.le_trans h1 h2)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk1LeK) hcj1NN)
  have hFlStepNN : 0 ≤ 6 * u64 * ((kBV.toNat : Rat) * M_lam0) + 8 * eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
      (Rat.mul_nonneg Rat.natCast_nonneg hMl0NN))
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
  have hCjStepNN : 0 ≤ (3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64 :=
    Rat.add_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) hEnv.2.2.2.2.1)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
        (Rat.mul_nonneg Rat.natCast_nonneg hcj1NN)))
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
  refine LeafDualComp.bwen_l0_card_node_dual_lower_gen_wp Γ hAddLo hAddHi hSubLo hMulHi hDot hNorm
    M_rh (l0CardDualFpErrK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0)
    (fun d => f64ValRat d ≤ dot P.y θ - (1 / 2) * normSq θ ∧
      dot P.y θ - (1 / 2) * normSq θ -
        80 * ((P.n : Rat) + 1) * u64 * ((P.n : Rat) * (Rg.M_y * M_rh + ratSq M_rh)) -
        80 * ((P.n : Rat) + 1) * eta64 ≤ f64ValRat d)
    (fun _ c => (c : Rat) * (6 * u64 * ((kBV.toNat : Rat) * M_lam0) + 8 * eta64))
    (fun _ c => (c : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64))
    hm hVal hlamLen hthetaLen hcjLen hcurLen hkLe hlamVal hThetaBd hLeaf hk1LeK hConj
    hMrNN hDotYBd hNormBd
    (fun lo1 hi2 hlo1Lo hlo1Hi hhi2Lo hhi2Hi =>
      dualFitK_ub (K := kBV.toNat) Rg hPpMax hkLe (θ := θ) (fun i => (hThetaBd i).2)
        (by dsimp only [M_rh] at hlo1Lo
            rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc,
              ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at hlo1Lo
            exact hlo1Lo)
        hlo1Hi hhi2Lo
        (by dsimp only [M_rh] at hhi2Hi; rwa [← Rat.add_assoc] at hhi2Hi))
    (fun _ h => h.1)
    (by simp) (by simp) (fun _ _ => Rat.le_refl) (fun _ _ => Rat.le_refl)
    (fun jF c flLo hassF1 hk1Eq hcLtK hFlHi hFlLo => by
      have hFlUbJ : rangeSum 0 jF.val fFl ≤ (c : Rat) * M_lam0 := by
        unfold rangeSum
        have h1 : finSum (fun k : Fin P.p => if 0 ≤ k.val ∧ k.val < jF.val then fFl k else 0) ≤
            finSum (fun k : Fin P.p => if decide (k.val < jF.val) && (a k == .fixed1) then M_lam0
              else 0) :=
          finSum_le fun k => by
            by_cases hlt : k.val < jF.val
            · cases ha : a k with
              | fixed1 =>
                simp only [hlt, Nat.zero_le, and_self, decide_true, beq_self_eq_true,
                  Bool.and_self, ↓reduceIte]; dsimp only [fFl]; simp only [ha, ↓reduceIte]
                exact hMl0Bd k
              | fixed0 =>
                simp only [hlt, Nat.zero_le, and_self, decide_true, ↓reduceIte]
                dsimp only [fFl]; simp only [ha, reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
              | undec => exact absurd ha (hLeaf k)
            · simp only [hlt, and_false, decide_false, Bool.false_and, Bool.false_eq_true,
                ↓reduceIte]; exact Rat.le_refl
        rw [finSum_ite_bool_const, ← hk1Eq] at h1; exact h1
      exact lam0_sum_lo_step_K (K := kBV.toNat) (c := c) (lW := lam0Ws.getD jF.val 0#64)
        hPpMax hkLe hcLtK jF.isLt hMl0NN hMl0200 hfFlNN hFlUbJ
        (by change (if decodeAssign P.p curBs jF = .fixed1 then lam0 jF else 0) ≤ M_lam0
            rw [ite_eq_left hassF1]; exact hMl0Bd jF)
        (by change f64ValRat (lam0Ws.getD jF.val 0#64) =
              (if decodeAssign P.p curBs jF = .fixed1 then lam0 jF else 0)
            rw [ite_eq_left hassF1]; exact (hlamVal jF).2)
        hFlHi hFlLo)
    (fun jF c cjHi hassF1 hk1Eq hcLtK hCjLo hCjHi => by
      have hne0 : a jF ≠ .fixed0 := by dsimp only [a]; rw [hassF1]; decide
      have hcjEq : B_a.conjCoord jF (B_a.xtVec θ jF) = Pl0.conjCoord jF (Pl0.xtVec θ jF) := by
        have h1 := leaf_conjCoord_eq Pl0 a jF (Pl0.xtVec θ jF); rw [ite_eq_right hne0] at h1
        exact h1
      have hCjSumAbsJ : (rangeSum 0 jF.val (fun q => B_a.conjCoord q (B_a.xtVec θ q))).abs ≤
          (c : Rat) * cj1 := by
        unfold rangeSum; refine Rat.le_trans (finSum_abs_le_l1 _) ?_; unfold l1Norm
        have h1 := finSum_le
          (f := fun k : Fin P.p => (if 0 ≤ k.val ∧ k.val < jF.val then
            B_a.conjCoord k (B_a.xtVec θ k) else 0).abs)
          (g := fun k : Fin P.p => if decide (k.val < jF.val) && (a k == .fixed1) then cj1 else 0)
          fun k => by
            by_cases hlt : k.val < jF.val
            · cases ha : a k with
              | undec => exact absurd ha (hLeaf k)
              | fixed0 =>
                have h0 : B_a.conjCoord k (B_a.xtVec θ k) = 0 := by
                  rw [leaf_conjCoord_eq Pl0 a k]; simp [ha]
                simp only [hlt, Nat.zero_le, and_self, decide_true, ↓reduceIte, h0,
                  show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
              | fixed1 =>
                simp only [hlt, Nat.zero_le, and_self, decide_true, beq_self_eq_true,
                  Bool.and_self, ↓reduceIte]
                exact leaf_conjCoord_abs_le_cj1 (P := Pl0) Rg a (fun i => (hThetaBd i).2) k
            · simp only [hlt, and_false, decide_false, Bool.false_and, Bool.false_eq_true,
                ↓reduceIte, show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
        rw [finSum_ite_bool_const, ← hk1Eq] at h1; exact h1
      exact conj_sum_hi_step_K (K := kBV.toNat) (c := c) (cjW := cjWs.getD jF.val 0#64)
        Rg hPpMax hkLe hcLtK jF.isLt
        (fun q => leaf_conjCoord_abs_le_cj1 (P := Pl0) Rg a (fun i => (hThetaBd i).2) q)
        hCjSumAbsJ hCjLo hCjHi
        (by rw [hcjEq]; exact (hConjTight jF hassF1).1)
        (by rw [hcjEq]; exact (hConjTight jF hassF1).2))
    (fun dualFitLo flLo cjHi rMuHi ⟨hdfUb, hdfLo⟩ hFlHi hFlLo hCjLo hCjHi hrmuGe hrmuLe => by
      have hk1LeR : (nodeFixed1Count a : Rat) ≤ (kBV.toNat : Rat) :=
        Rat.natCast_le_natCast.mpr hk1LeK
      have hFlLoK : finSum fFl - (kBV.toNat : Rat) * (6 * u64 * ((kBV.toNat : Rat) * M_lam0) +
          8 * eta64) ≤ f64ValRat flLo :=
        Rat.le_trans (by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
          exact Rat.add_le_add_left.mpr (Rat.neg_le_neg
            (Rat.mul_le_mul_of_nonneg_right hk1LeR hFlStepNN))) hFlLo
      have hCjHiK : f64ValRat cjHi ≤ finSum (fun c => B_a.conjCoord c (B_a.xtVec θ c)) +
          (kBV.toNat : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) :=
        Rat.le_trans hCjHi (Rat.add_le_add_left.mpr
          (Rat.mul_le_mul_of_nonneg_right hk1LeR hCjStepNN))
      exact leaf_dual_exit_bound_K (K := kBV.toNat) Rg hPpMax hkLe hMl0NN hMl0200
        (θ := θ) (fun i => (hThetaBd i).2) hdfUb hdfLo hFlNN hFlUb hFlHi hFlLoK hCjAbs hCjLo
        hCjHiK hrmuGe hrmuLe)
    hQ

#assert_std3 bwen_l0_card_compute_conj_k_comp_wp
#assert_std3 bwen_l0_card_node_dual_lower_k_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedDualComp
