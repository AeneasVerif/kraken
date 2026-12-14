/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedDualMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualMathComp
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

private c0_subexpr! cardNdlKLoopSub from bwen_l0_card_node_dual_lower_body at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_call "iv_dot_f64", callSkip 1,
   to_jnz 1, jnzT, to_call "iv_norm2_sq_f64", callSkip 1, to_jnz 1, jnzT,
   to_call "f64_mul_hi", callSkip 1, to_call "f64_sub_lo", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! cardNdlKExitSub from cardNdlKLoopSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF]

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

private theorem card_ndl_k_exit_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoCompSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    {probPtr lam0Ptr stPtr kBV dualFitLo flLo cjHi k1BV : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws thetaWs cjWs : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {cert2 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ j : Fin P.p, lam0 j ≤ M_lam0)
    (hkLe : kBV.toNat ≤ P.p) (hk1LeK : k1BV.toNat ≤ kBV.toNat)
    (hk1Eq : k1BV.toNat = nodeFixed1Count (decodeAssign P.p curBs))
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p curBs j ≠ .undec)
    (hThetaBd : ∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ l0LeafMrHatK kBV.toNat Rg.M_y Rg.M_X Rg.M_β)
    (hConj : ConjBounds P (decodeAssign P.p curBs)
      (fun i => f64ValRat (thetaWs.getD i.val 0#64)) cjWs)
    (hdfF : f64IsFinite dualFitLo = true) (hFlF : f64IsFinite flLo = true)
    (hCjF : f64IsFinite cjHi = true)
    (hdfUb : f64ValRat dualFitLo ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
        (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)))
    (hdfLo : dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      80 * ((P.n : Rat) + 1) * u64 * ((P.n : Rat) * (Rg.M_y *
        l0LeafMrHatK kBV.toNat Rg.M_y Rg.M_X Rg.M_β +
        ratSq (l0LeafMrHatK kBV.toNat Rg.M_y Rg.M_X Rg.M_β))) -
      80 * ((P.n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hFlHi : f64ValRat flLo ≤ finSum (fun k : Fin P.p =>
      if decodeAssign P.p curBs k = .fixed1 then lam0 k else 0))
    (hFlLo : finSum (fun k : Fin P.p => if decodeAssign P.p curBs k = .fixed1 then lam0 k else 0) -
      (kBV.toNat : Rat) * (6 * u64 * ((kBV.toNat : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hCjCLo : finSum (fun k : Fin P.p =>
      if decodeAssign P.p curBs k = .fixed1 then f64ValRat (cjWs.getD k.val 0#64) else 0) ≤
        f64ValRat cjHi)
    (hCjLo : finSum (fun c : Fin P.p =>
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)).conjCoord c
        (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c)) ≤ f64ValRat cjHi)
    (hCjHi : f64ValRat cjHi ≤
      finSum (fun c : Fin P.p =>
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
          (decodeAssign P.p curBs)).conjCoord c
          (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c)) +
      (kBV.toNat : Rat) * ((3 / 2) *
        l0CardDualConjDeltaK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ +
        16 * u64 * ((kBV.toNat : Rat) * (Rg.M_β *
          (l0CardDualMvK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
          Rg.M_ρ * ratSq Rg.M_β)) + 16 * eta64))
    (hm2Exp :
      (array64 stPtr [cert2.D_lo, cert2.P_hi, cert2.gap_hi, cert2.rad_hi, cert2.tmp_lo,
          cert2.tmp_hi, cert2.certified, cert2.screenedCount, cert2.errCode,
          st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
          st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
          st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        array64 lam0Ptr lam0Ws ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆
        (ProbMem probPtr ps pb ⋆ array64 st0.pThetaCand thetaWs ⋆ R)) m2)
    (hQ : ∀ (cert' : BwenCertOutStruct) (m' : Mem 64),
      let a := decodeAssign P.p curBs
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
      let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr { st0 with cert := cert' } ⋆
        array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
      f64IsFinite cert'.D_lo = true →
      L0CardNodeDualCert P lam0 a kBV.toNat θ 0 (f64ValRat cert'.D_lo) C →
      (f64ValRat cert'.D_lo).abs ≤ pow2Z 900 →
      Pl0.nodeDualObj a θ -
        l0CardDualFpErrK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤
        f64ValRat cert'.D_lo →
      Q (true, ()) m') :
    wp Γ Q X (cardNdlKExitSub stPtr kBV 0#64 dualFitLo flLo cjHi k1BV) m2 := by
  let a := decodeAssign P.p curBs
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let fFl : Fin P.p → Rat := fun k => if a k = .fixed1 then lam0 k else 0
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hrLt53 : (kBV - k1BV).toNat < 2 ^ 53 := by
    have hsub : (kBV - k1BV).toNat = kBV.toNat - k1BV.toNat := by rw [BitVec.toNat_sub]; omega
    unfold l0CardMaxP at hPpMax; omega
  have hrExact := uitofp64_exact_lt_2_53 (kBV - k1BV).toNat hrLt53
  unfold cardNdlKExitSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call
        (vs := (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64 (kBV - k1BV).toNat),
          0#64, ())) rfl
        (hMulHi (_, 0#64, ()) m2 _ X
          ⟨hrExact.1, f64IsFinite_zero,
            by rw [f64ValRat_zero, show f64ValRat _ * 0 = 0 by grind,
              show (0 : Rat).abs = 0 by decide]; exact Rat.le_of_lt (pow2Z_pos 950),
            fun rMuHi hrMuF hrmuGe hrmuLe => ?_⟩)
      rw [f64ValRat_zero, show f64ValRat _ * 0 = 0 by grind] at hrmuGe hrmuLe
      rw [show (0 : Rat).abs = 0 by decide] at hrmuLe
      have hrMuNotBad := (f64IsFinite_iff_expMask rMuHi).mp hrMuF
      have hFlNN : 0 ≤ finSum fFl := finSum_nonneg fun k => by
        dsimp only [fFl]; split; exact (hl0.2.2.2 k).2.2; exact Rat.le_refl
      have hFlUb : finSum fFl ≤ (kBV.toNat : Rat) * M_lam0 := by
        have h1 : finSum fFl ≤ finSum (fun k : Fin P.p => if a k == .fixed1 then M_lam0 else 0) :=
          finSum_le fun k => by
            dsimp only [fFl]; cases ha : a k with
            | fixed1 => simp only [beq_self_eq_true, ↓reduceIte]; exact hMl0Bd k
            | fixed0 => simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]; exact Rat.le_refl
            | undec => exact absurd ha (hLeaf k)
        rw [finSum_ite_bool_const] at h1
        have hle := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (by unfold nodeFixed1Count at hk1Eq; rw [← hk1Eq]; exact
            hk1LeK : finCount (fun k => a k == .fixed1) ≤ kBV.toNat))
          hMl0NN
        grind
      let cj1 := Rg.M_β * (l0CardDualMvK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
        Rg.M_ρ * ratSq Rg.M_β
      have hcj1NN : 0 ≤ cj1 :=
        Rat.add_nonneg
          (Rat.mul_nonneg Rg.hMβ (Rat.add_nonneg (l0CardDualMvK_pow2_bounds Rg hPpMax hkLe).1
            Rg.hMlam))
          (Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β))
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
        have hle := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (by unfold nodeFixed1Count at hk1Eq; rw [← hk1Eq]; exact
            hk1LeK : finCount (fun c => a c == .fixed1) ≤ kBV.toNat))
          hcj1NN
        grind
      have hEx := leaf_dual_exit_bound_K (K := kBV.toNat) Rg hPpMax hkLe hMl0NN hMl0200
        (θ := θ) (fun i => (hThetaBd i).2) hdfUb hdfLo hFlNN hFlUb hFlHi hFlLo hCjAbs hCjLo hCjHi
        hrmuGe (by grind)
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (cjHi, rMuHi, ())) rfl
            (hAddHi (cjHi, rMuHi, ()) m2 _ X ⟨hCjF, hrMuF, hEx.1,
              fun subHi hsubF hsubGe hsubLe => ?_⟩)
          refine head_wp_call (vs := (dualFitLo, flLo, ())) rfl
            (hAddLo (dualFitLo, flLo, ()) m2 _ X ⟨hdfF, hFlF, hEx.2.1,
              fun baseLo hbaseF hbaseGe hbaseLe => ?_⟩)
          have hEx2 := hEx.2.2 subHi baseLo hsubGe hsubLe hbaseGe hbaseLe
          refine head_wp_call (vs := (baseLo, subHi, ())) rfl
            (hSubLo (baseLo, subHi, ()) m2 _ X ⟨hbaseF, hsubF, hEx2.1,
              fun dLoBit hdLoF hdGe hdLe => ?_⟩)
          have ⟨hd900, hdLb⟩ := hEx2.2 dLoBit hdGe hdLe
          have hdNotBad := (f64IsFinite_iff_expMask dLoBit).mp hdLoF
          sym =>
            fsteps_nogrp
            tactic =>
              have hCjMatch : finSum (fun k : Fin P.p =>
                  (match a k with
                  | .fixed0 => 0
                  | .fixed1 => C k
                  | .undec => max 0 (C k - lam0 k - 0))) ≤ f64ValRat cjHi := by
                have heq : finSum (fun k : Fin P.p =>
                    (match a k with
                    | .fixed0 => 0
                    | .fixed1 => C k
                    | .undec => max 0 (C k - lam0 k - 0))) =
                    finSum (fun k : Fin P.p => if a k = .fixed1 then C k else 0) :=
                  finSum_congr fun k => by
                    cases hak : a k with
                    | fixed0 => simp | fixed1 => simp | undec => exact absurd hak (hLeaf k)
                rw [heq]; exact hCjCLo
              have hNodeEq : Pl0.nodeDualObj a θ =
                  dot P.y θ - (1 / 2) * normSq θ + finSum fFl -
                    finSum (fun k => B_a.conjCoord k (B_a.xtVec θ k)) := by
                unfold L0BwenProb.nodeDualObj
                have h2 : finSum (fun k : Fin P.p => Pl0.nodeConjCoord k (a k) (Pl0.xtVec θ k)) =
                    finSum (fun k => B_a.conjCoord k (B_a.xtVec θ k)) - finSum fFl := by
                  rw [← finSum_sub]
                  refine finSum_congr fun k => ?_
                  unfold L0BwenProb.nodeConjCoord; rw [leaf_conjCoord_eq Pl0 a k]
                  dsimp only [fFl]
                  cases hak : a k with
                  | fixed0 => simp; grind
                  | fixed1 =>
                    simp only [show NodeState.fixed1 ≠ NodeState.fixed0 by decide, ↓reduceIte]; rfl
                  | undec => exact absurd hak (hLeaf k)
                rw [h2]
                let x := dot P.y θ - (1 / 2) * normSq θ
                let y := finSum (fun k => B_a.conjCoord k (B_a.xtVec θ k))
                let z := finSum fFl
                change x - (y - z) = x + z - y; grind
              refine hQ { cert2 with D_lo := dLoBit } _ ?_ hdLoF
                ⟨fun k hk => (hConj k hk).2, Rat.le_refl, by rw [← hk1Eq]; exact hk1LeK, ?_⟩
                hd900 (by rw [hNodeEq]; exact hdLb)
              · unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
                simp only [List.cons_append, List.nil_append]; framecalc
              · have h0mul : ((kBV.toNat - nodeFixed1Count a : Nat) : Rat) * 0 = 0 := by grind
                have hflE : f64ValRat flLo ≤ finSum (fun k : Fin P.p =>
                    if a k = .fixed1 then lam0 k else 0) := hFlHi
                clear hConj hEx hEx2 hCjLo hCjHi hdfLo hFlLo hFlNN hFlUb hCjAbs
                  hsubLe hbaseGe hdGe hd900 hdLb hNodeEq
                grind

private theorem card_ndl_k_loop_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoCompSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    {probPtr lam0Ptr stPtr kBV pBV dualFitLo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws thetaWs cjWs : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {cert2 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hpBV : pBV = ps.p) (hVal : ValidatedProb ps pb P)
    (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hMl0Bd : ∀ j : Fin P.p, lam0 j ≤ M_lam0)
    (hlamLen : lam0Ws.length = P.p) (hcjLen : cjWs.length = P.p) (hcurLen : P.p ≤ curBs.length)
    (hkLe : kBV.toNat ≤ P.p) (hk1LeK : nodeFixed1Count (decodeAssign P.p curBs) ≤ kBV.toNat)
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p curBs j ≠ .undec)
    (hlamVal : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hThetaBd : ∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ l0LeafMrHatK kBV.toNat Rg.M_y Rg.M_X Rg.M_β)
    (hConj : ConjBounds P (decodeAssign P.p curBs)
      (fun i => f64ValRat (thetaWs.getD i.val 0#64)) cjWs)
    (hConjTight : ∀ j : Fin P.p, decodeAssign P.p curBs j = .fixed1 →
      let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      Pl0.conjCoord j (Pl0.xtVec θ j) ≤ f64ValRat (cjWs.getD j.val 0#64) ∧
      f64ValRat (cjWs.getD j.val 0#64) ≤ Pl0.conjCoord j (Pl0.xtVec θ j) +
        l0CardDualConjDeltaK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ)
    (hdfF : f64IsFinite dualFitLo = true)
    (hdfUb : f64ValRat dualFitLo ≤
      dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
        (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)))
    (hdfLo : dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) -
      80 * ((P.n : Rat) + 1) * u64 * ((P.n : Rat) * (Rg.M_y *
        l0LeafMrHatK kBV.toNat Rg.M_y Rg.M_X Rg.M_β +
        ratSq (l0LeafMrHatK kBV.toNat Rg.M_y Rg.M_X Rg.M_β))) -
      80 * ((P.n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hm2Exp :
      (array64 stPtr [cert2.D_lo, cert2.P_hi, cert2.gap_hi, cert2.rad_hi, cert2.tmp_lo,
          cert2.tmp_hi, cert2.certified, cert2.screenedCount, cert2.errCode,
          st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
          st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
          st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        array64 lam0Ptr lam0Ws ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆
        (ProbMem probPtr ps pb ⋆ array64 st0.pThetaCand thetaWs ⋆ R)) m2)
    (hQ : ∀ (cert' : BwenCertOutStruct) (m' : Mem 64),
      let a := decodeAssign P.p curBs
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
      let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr { st0 with cert := cert' } ⋆
        array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
      f64IsFinite cert'.D_lo = true →
      L0CardNodeDualCert P lam0 a kBV.toNat θ 0 (f64ValRat cert'.D_lo) C →
      (f64ValRat cert'.D_lo).abs ≤ pow2Z 900 →
      Pl0.nodeDualObj a θ -
        l0CardDualFpErrK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤
        f64ValRat cert'.D_lo →
      Q (true, ()) m') :
    wp Γ Q X (cardNdlKLoopSub lam0Ptr stPtr kBV 0#64 pBV dualFitLo) m2 := by
  subst hpBV
  let a := decodeAssign P.p curBs
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let fFl : Fin P.p → Rat := fun k => if a k = .fixed1 then lam0 k else 0
  let fCjC : Fin P.p → Rat := fun k => if a k = .fixed1 then C k else 0
  let cj1 := Rg.M_β * (l0CardDualMvK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
    Rg.M_ρ * ratSq Rg.M_β
  let M_cj := (kBV.toNat : Rat) * cj1
  let δ_c := l0CardDualConjDeltaK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
  have hPp : ps.p.toNat = P.p := hVal.2.1; have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hEnv := dualK_pow2_envelopes Rg hPpMax hkLe hMl0NN hMl0200
  have hδcNN : 0 ≤ δ_c := hEnv.2.2.2.2.1
  have hcj1NN : 0 ≤ cj1 :=
    Rat.add_nonneg
      (Rat.mul_nonneg Rg.hMβ (Rat.add_nonneg (l0CardDualMvK_pow2_bounds Rg hPpMax hkLe).1 Rg.hMlam))
      (Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β))
  have hMcjNN : 0 ≤ M_cj := Rat.mul_nonneg Rat.natCast_nonneg hcj1NN
  have hfFlNN : ∀ k : Fin P.p, 0 ≤ fFl k := fun k => by
    dsimp only [fFl]; split; exact (hl0.2.2.2 k).2.2; exact Rat.le_refl
  have hcntLeK : ∀ jN, finCount (fun k : Fin P.p => decide (k.val < jN) && (a k == .fixed1)) ≤
      kBV.toNat := fun jN =>
    Nat.le_trans (finCount_le fun k hk => by simp only [Bool.and_eq_true] at hk; exact hk.2) hk1LeK
  unfold cardNdlKLoopSub
  refine wp_loop_inv_same (ts := [f64, f64, i64, i64])
    (fun (flLo, cjHi, k1BV, j, ()) =>
      j.toNat ≤ P.p ∧ f64IsFinite flLo = true ∧ f64IsFinite cjHi = true ∧
      k1BV.toNat = finCount (fun k : Fin P.p => (decide (k.val < j.toNat)) && (a k == .fixed1)) ∧
      k1BV.toNat ≤ j.toNat ∧
      f64ValRat flLo ≤ rangeSum 0 j.toNat fFl ∧
      rangeSum 0 j.toNat fFl - (k1BV.toNat : Rat) * (6 * u64 * ((kBV.toNat : Rat) * M_lam0) + 8 *
        eta64) ≤
        f64ValRat flLo ∧
      rangeSum 0 j.toNat fCjC ≤ f64ValRat cjHi ∧
      rangeSum 0 j.toNat (fun c => B_a.conjCoord c (B_a.xtVec θ c)) ≤ f64ValRat cjHi ∧
      f64ValRat cjHi ≤ rangeSum 0 j.toNat (fun c => B_a.conjCoord c (B_a.xtVec θ c)) +
        (k1BV.toNat : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64))
    (fun (_, _, _, j, ()) => P.p - j.toNat)
    (fun Jt hJt => by
      sym =>
        fsteps
        tactic =>
          have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
          have hz0n : ((0 : BitVec 64)).toNat = 0 := rfl
          refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero, (finCount_range_zero _).symm,
            Nat.le_refl _,
            by rw [hz0, hz0n, rangeSum_zero_eq]; exact Rat.le_refl,
            by rw [hz0, hz0n, rangeSum_zero_eq]; simp; grind,
            by rw [hz0, hz0n, rangeSum_zero_eq]; exact Rat.le_refl,
            by rw [hz0, hz0n, rangeSum_zero_eq]; exact Rat.le_refl,
            by rw [hz0, hz0n, rangeSum_zero_eq]; simp; grind⟩)
    (fun Jt (flLo, cjHi, k1BV, j, ()) ⟨hjLe, hFlF, hCjF, hk1Eq, hk1Le,
        hFlHi, hFlLo, hCjCLo, hCjLo, hCjHi⟩ ihL => ?_)
  sym =>
    fsteps_nogrp
    · fstep
      ftactic =>
        have hjLt : j.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
        have hk1_1 := bv64_add1_toNat k1BV (by unfold l0CardMaxP at hPpMax; omega)
        let jF : Fin P.p := ⟨j.toNat, hjLt⟩
        have hCurJ := getElem_eq_getD curBs 0#8 (show j.toNat < curBs.length by omega) rfl
        have hCjJ := getElem_eq_getD cjWs 0#64 (show j.toNat < cjWs.length by omega) rfl
        have hLamJ := getElem_eq_getD lam0Ws 0#64 (show j.toNat < lam0Ws.length by omega) rfl
        have hJstep : ∀ flN cjN k1N : BitVec 64,
            f64IsFinite flN = true → f64IsFinite cjN = true →
            k1N.toNat = finCount (fun k : Fin P.p =>
              (decide (k.val < j.toNat + 1)) && (a k == .fixed1)) →
            k1N.toNat ≤ j.toNat + 1 →
            f64ValRat flN ≤ rangeSum 0 (j.toNat + 1) fFl →
            rangeSum 0 (j.toNat + 1) fFl - (k1N.toNat : Rat) *
              (6 * u64 * ((kBV.toNat : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flN →
            rangeSum 0 (j.toNat + 1) fCjC ≤ f64ValRat cjN →
            rangeSum 0 (j.toNat + 1) (fun c => B_a.conjCoord c (B_a.xtVec θ c)) ≤ f64ValRat cjN →
            f64ValRat cjN ≤ rangeSum 0 (j.toNat + 1) (fun c => B_a.conjCoord c (B_a.xtVec θ c)) +
              (k1N.toNat : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) →
            True ∧ J (flN, cjN, k1N, ()) m2 := by
          intro flN cjN k1N hfn hcn hk1N hk1Nle h1 h2 h2c h3 h4
          refine ⟨trivial, hJ (flN, cjN, k1N, ()) m2 ?_⟩; clear hJ
          have hfnb := (f64IsFinite_iff_expMask flN).mp hfn
          have hcnb := (f64IsFinite_iff_expMask cjN).mp hcn
          sym =>
            fstep
            ftactic =>
              have hErrJ : (flN &&& 0x7FF0000000000000#64 = 0x7FF0000000000000#64 ∨
                  cjN &&& 0x7FF0000000000000#64 = 0x7FF0000000000000#64) → J () m2 := fun h => by
                rcases h with h1 | h2
                · exact absurd h1 hfnb
                · exact absurd h2 hcnb
              clear hJ
              sym =>
                fsteps_nogrp
                · tactic => rw [hj1]; omega
                · tactic =>
                    rw [hj1]; exact ⟨by omega, hfn, hcn, hk1N, hk1Nle, h1, h2, h2c, h3, h4⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hf1 : curBs[j.toNat]'(by omega) = 2#8 :=
                (bv8_zext32_eq_iff _ 2 (by decide)).mp (by assumption)
              have hassF1 : a jF = .fixed1 := by
                dsimp only [a, decodeAssign, jF]; rw [← hCurJ, hf1]; rfl
              have hne0 : a jF ≠ .fixed0 := by rw [hassF1]; decide
              have hcjWFin : f64IsFinite (cjWs[j.toNat]'(by omega)) = true :=
                hCjJ ▸ (hConj jF hne0).1
              have hcjNotBad := (f64IsFinite_iff_expMask _).mp hcjWFin
              have hk1Inc : (k1BV + 1).toNat =
                  finCount (fun k : Fin P.p => decide (k.val < j.toNat +
                    1) && (a k == .fixed1)) := by
                rw [hk1_1, hk1Eq, finCount_range_step _ hjLt, hassF1]; rfl
              have hk1LtK : k1BV.toNat < kBV.toNat := by
                have := hcntLeK (j.toNat + 1); rw [← hk1Inc, hk1_1] at this; omega
              have hFlUbJ : rangeSum 0 j.toNat fFl ≤ (k1BV.toNat : Rat) * M_lam0 := by
                unfold rangeSum
                have h1 : finSum (fun k : Fin P.p => if 0 ≤ k.val ∧ k.val <
                  j.toNat then fFl k else 0) ≤
                    finSum (fun k : Fin P.p => if decide (k.val <
                      j.toNat) && (a k == .fixed1) then M_lam0 else 0) :=
                  finSum_le fun k => by
                    by_cases hlt : k.val < j.toNat
                    · cases ha : a k with
                      | fixed1 =>
                        simp only [hlt, Nat.zero_le, and_self, decide_true, beq_self_eq_true,
                          Bool.and_self, ↓reduceIte]; dsimp only [fFl]; simp only [ha, ↓reduceIte]
                        exact hMl0Bd k
                      | fixed0 =>
                        simp only [hlt, Nat.zero_le, and_self, decide_true, ↓reduceIte]
                        dsimp only [fFl]; simp only [ha, reduceCtorEq, ↓reduceIte]
                        exact Rat.le_refl
                      | undec => exact absurd ha (hLeaf k)
                    · simp only [hlt, and_false, decide_false, Bool.false_and, Bool.false_eq_true,
                        ↓reduceIte]; exact Rat.le_refl
                rw [finSum_ite_bool_const, ← hk1Eq] at h1; exact h1
              have hflSt := lam0_sum_lo_step_K (K := kBV.toNat) (c := k1BV.toNat)
                (lW := lam0Ws[j.toNat]'(by omega)) hPpMax hkLe hk1LtK hjLt hMl0NN hMl0200 hfFlNN
                hFlUbJ
                (by change (if a jF = .fixed1 then lam0 jF else 0) ≤ M_lam0
                    simp only [hassF1, ↓reduceIte]; exact hMl0Bd jF)
                (by change f64ValRat (lam0Ws[j.toNat]'(by omega)) =
                      (if a jF = .fixed1 then lam0 jF else 0)
                    simp only [hassF1, ↓reduceIte]; rw [hLamJ]; exact (hlamVal jF).2)
                hFlHi hFlLo
              have hcjEq :
                  B_a.conjCoord jF (B_a.xtVec θ jF) = Pl0.conjCoord jF (Pl0.xtVec θ jF) := by
                have h1 := leaf_conjCoord_eq Pl0 a jF (Pl0.xtVec θ jF)
                rw [ite_eq_right hne0] at h1; exact h1
              have hCjSumAbsJ : (rangeSum 0 j.toNat (fun c => B_a.conjCoord c (B_a.xtVec θ
                c))).abs ≤
                  (k1BV.toNat : Rat) * cj1 := by
                unfold rangeSum; refine Rat.le_trans (finSum_abs_le_l1 _) ?_; unfold l1Norm
                have h1 := finSum_le
                  (f := fun k : Fin P.p => (if 0 ≤ k.val ∧ k.val < j.toNat then
                    B_a.conjCoord k (B_a.xtVec θ k) else 0).abs)
                  (g := fun k : Fin P.p => if decide (k.val <
                    j.toNat) && (a k == .fixed1) then cj1 else 0)
                  fun k => by
                    by_cases hlt : k.val < j.toNat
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
              have hcjSt := conj_sum_hi_step_K (K := kBV.toNat) (c := k1BV.toNat)
                (cjW := cjWs[j.toNat]'(by omega)) Rg hPpMax hkLe hk1LtK hjLt
                (fun c => leaf_conjCoord_abs_le_cj1 (P := Pl0) Rg a (fun i => (hThetaBd i).2) c)
                hCjSumAbsJ hCjLo hCjHi
                (by rw [hcjEq, hCjJ]; exact (hConjTight jF hassF1).1)
                (by rw [hcjEq, hCjJ]; exact (hConjTight jF hassF1).2)
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call (vs := (flLo, lam0Ws[j.toNat]'(by omega), ())) rfl
                    (hAddLo (flLo, lam0Ws[j.toNat]'(by omega), ()) m2 _ X
                      ⟨hFlF, hLamJ ▸ (hlamVal jF).1, hflSt.1, fun flN hflNF hflGe hflLe => ?_⟩)
                  have ⟨hFlNHi, hFlNLo⟩ := hflSt.2 flN hflGe hflLe
                  refine head_wp_call (vs := (cjHi, cjWs[j.toNat]'(by omega), ())) rfl
                    (hAddHi (cjHi, cjWs[j.toNat]'(by omega), ()) m2 _ X
                      ⟨hCjF, hcjWFin, hcjSt.1, fun cjN hcjNF hcjGe hcjLe => ?_⟩)
                  have ⟨hCjNLo, hCjNHi⟩ := hcjSt.2 cjN hcjGe hcjLe
                  have hStepCjC := rangeSum_step (p := P.p) (f := fCjC) (Nat.zero_le j.toNat) hjLt
                  have hCjCV : fCjC jF = f64ValRat (cjWs[j.toNat]'(by omega)) := by
                    dsimp only [fCjC, C, jF]; rw [ite_eq_left hassF1, hCjJ]
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      exact (hJstep flN cjN (k1BV + 1) hflNF hcjNF hk1Inc
                        (by rw [hk1_1]; omega) hFlNHi (by rw [hk1_1]; exact hFlNLo)
                        (by rw [hStepCjC, hCjCV]; grind) hCjNLo (by rw [hk1_1]; exact hCjNHi)).2
          · tactic =>
              have hf1 : curBs[j.toNat]'(by omega) = 2#8 :=
                (bv8_zext32_eq_iff _ 2 (by decide)).mp (by assumption)
              have hassF1 : a jF = .fixed1 := by
                dsimp only [a, decodeAssign, jF]; rw [← hCurJ, hf1]; rfl
              have hne0 : a jF ≠ .fixed0 := by rw [hassF1]; decide
              exact absurd (by assumption)
                ((f64IsFinite_iff_expMask _).mp (hCjJ ▸ (hConj jF hne0).1))
          · fstep
            ftactic =>
              have hne2 : curBs[j.toNat]'(by omega) ≠ 2#8 := fun h =>
                (by assumption : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 2#32)
                  ((bv8_zext32_eq_iff _ 2 (by decide)).mpr h)
              have hf0 : curBs[j.toNat]'(by omega) = 1#8 :=
                Classical.byContradiction fun hne1 => hLeaf jF (by
                  dsimp only [a, decodeAssign, jF]; rw [← hCurJ]
                  unfold decodeNodeState; simp [hne1, hne2])
              have hf0z : (curBs[j.toNat]'(by omega)).zeroExtend 32 = 1#32 :=
                (bv8_zext32_eq_iff _ 1 (by decide)).mpr hf0
              have hassF0 : a jF = .fixed0 := by
                dsimp only [a, decodeAssign, jF]; rw [← hCurJ, hf0]; rfl
              have hneF1 : a jF ≠ .fixed1 := by rw [hassF0]; decide
              have hJ2 : True ∧ J (cjHi, ()) m2 := by
                refine ⟨trivial, hJ (cjHi, ()) m2 ?_⟩; clear hJ
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have hStepFl := rangeSum_step (p := P.p) (f := fFl) (Nat.zero_le j.toNat) hjLt
                    have hStepCjC := rangeSum_step (p := P.p) (f := fCjC) (Nat.zero_le j.toNat) hjLt
                    have hStepCj := rangeSum_step (p := P.p)
                      (f := fun c => B_a.conjCoord c (B_a.xtVec θ c)) (Nat.zero_le j.toNat) hjLt
                    have hFl0 : fFl jF = 0 := by dsimp only [fFl]; simp [hneF1]
                    have hCjC0 : fCjC jF = 0 := by dsimp only [fCjC]; simp [hneF1]
                    have hCj0 : B_a.conjCoord jF (B_a.xtVec θ jF) = 0 := by
                      rw [leaf_conjCoord_eq Pl0 a jF]; simp [hassF0]
                    exact (hJstep flLo cjHi k1BV hFlF hCjF
                      (by rw [hk1Eq, finCount_range_step _ hjLt, hassF0]; rfl) (by omega)
                      (by rw [hStepFl, hFl0]; grind) (by rw [hStepFl, hFl0]; grind)
                      (by rw [hStepCjC, hCjC0]; grind) (by rw [hStepCj, hCj0]; grind)
                      (by rw [hStepCj, hCj0]; grind)).2
              clear hJ
              sym =>
                fsteps_nogrp
                tactic => exact hJ2.2
    · tactic =>
        have hjEq : j.toNat = P.p := by omega
        have hk1EqFull : k1BV.toNat = nodeFixed1Count a := by
          rw [hk1Eq, hjEq, finCount_range_full]; rfl
        have hgt : kBV.toNat < k1BV.toNat := by assumption
        dsimp only [a] at hk1EqFull; omega
    · ftactic =>
        have hjEq : j.toNat = P.p := by omega
        have hk1EqFull : k1BV.toNat = nodeFixed1Count a := by
          rw [hk1Eq, hjEq, finCount_range_full]; rfl
        rw [hjEq] at hFlHi hFlLo hCjCLo hCjLo hCjHi
        simp only [rangeSum_full_eq] at hFlHi hFlLo hCjCLo hCjLo hCjHi
        have hk1LeKR : (k1BV.toNat : Rat) ≤ (kBV.toNat : Rat) :=
          Rat.natCast_le_natCast.mpr (by rw [hk1EqFull]; exact hk1LeK)
        have hFlLoK : finSum fFl - (kBV.toNat : Rat) *
            (6 * u64 * ((kBV.toNat : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo := by
          have := Rat.mul_le_mul_of_nonneg_right hk1LeKR
            (by have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (Rat.natCast_nonneg
              (a := kBV.toNat)) hMl0NN)
                have := eta64_pos; grind : 0 ≤ 6 * u64 * ((kBV.toNat : Rat) * M_lam0) + 8 * eta64)
          grind
        have hCjHiK : f64ValRat cjHi ≤ finSum (fun c => B_a.conjCoord c (B_a.xtVec θ c)) +
            (kBV.toNat : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) := by
          have := Rat.mul_le_mul_of_nonneg_right hk1LeKR
            (by have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMcjNN; have := eta64_pos; grind :
              0 ≤ (3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64)
          grind
        exact card_ndl_k_exit_wp Γ hAddLo hAddHi hSubLo hMulHi hMl0NN hMl0200 hMl0Bd hkLe
          (by rw [hk1EqFull]; exact hk1LeK) hk1EqFull hLeaf hThetaBd hConj hdfF hFlF hCjF hdfUb
          hdfLo hFlHi hFlLoK hCjCLo hCjLo hCjHiK hm2Exp hQ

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
  subst hmu0; unfold Func.wp bwen_l0_card_node_dual_lower_body
  let M_rh := l0LeafMrHatK kBV.toNat Rg.M_y Rg.M_X Rg.M_β
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
  have hmExp :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
          ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
          st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
          st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
          st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
          st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
         array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
         array64 ps.pHi pb.hiWs ⋆
         (if ps.nGroups = 0#64 then emp
          else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
               array (t := i32) ps.pGroupKind pb.gKindWs ⋆
               array64 ps.pGroupW pb.gWws) ⋆
         array64 lam0Ptr lam0Ws ⋆ array64 st0.pThetaCand thetaWs ⋆
         array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R)) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenL0CardStateMem
      BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hm
    simp only [List.cons_append, List.nil_append] at hm; exact sep_cast hm (by sep_perm)
  have hGe0 : fcmpLeaf .ge .d 0#64 0#64 = true := by decide
  sym =>
    fsteps_nogrp; fstep
    ftactic =>
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hmDot :
              (cell64 (stPtr + 32#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 40#64) st0.cert.tmp_hi ⋆
                (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi] ⋆
                 array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount,
                   st0.cert.errCode] ⋆
                 array64 (stPtr + 72#64)
                   [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                    st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
                    st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
                 ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                 array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
                 array (t := i8) st0.pCurAssign curBs ⋆ R)) mem := by
            rw [LeafDualMathComp.cardStateMem_split_cert,
              LeafDualMathComp.bwenCertOutMem_split_tmp] at hm
            exact sep_cast hm (by sep_perm)
          have hDotRead : ∀ mR,
              (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi] ⋆
               array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount,
                 st0.cert.errCode] ⋆
               array64 (stPtr + 72#64)
                 [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                  st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
                  st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
               ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
               array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
               array (t := i8) st0.pCurAssign curBs ⋆ R) mR →
              (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧
              (∃ Rb, (array64 st0.pThetaCand thetaWs ⋆ Rb) mR) := fun mR hmR => by
            refine ⟨?_, ⟨_, sep_cast hmR (by sep_perm)⟩⟩
            unfold ProbMem BwenProbMem BwenProbStruct.toWords at hmR
            exact ⟨_, sep_cast hmR (by sep_perm)⟩
          clear hmExp
          refine head_wp_call
            (vs := (ps.pY, st0.pThetaCand, ps.n, stPtr + 32#64, stPtr + 40#64, ())) rfl
            (hDot (ps.pY, st0.pThetaCand, ps.n, stPtr + 32#64, stPtr + 40#64, ()) mem _ X
              ⟨pb.yWs, thetaWs, st0.cert.tmp_lo, st0.cert.tmp_hi, _, Rg.M_y, M_rh,
                hmDot, hDotRead, by rw [hPn]; exact hYLen, by rw [hPn]; exact hthetaLen,
                by rw [hPn]; exact P.hn.1, by rw [hPn]; exact P.hn.2, Rg.hMy, hMrNN,
                by rw [hPn]; exact hDotYBd, fun i => ⟨(hYVal ⟨i.val, by omega⟩).1,
                  by rw [(hYVal ⟨i.val, by omega⟩).2]; exact Rg.hy ⟨i.val, by omega⟩,
                  (hThetaBd ⟨i.val, by omega⟩).1, (hThetaBd ⟨i.val, by omega⟩).2⟩,
                fun lo1 hi1 m1 hm1 hlo1F _ hlo1Lo hlo1Hi _ _ => ?_⟩)
          have hDotYEq := dot_eq_prob_y (thetaWs := thetaWs) (fun i => (hYVal i).2) hPn
          rw [hDotYEq] at hlo1Lo hlo1Hi
          rw [hPn] at hlo1Lo
          have hm1Cell : (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi,
              st0.cert.rad_hi, lo1, hi1, st0.cert.certified, st0.cert.screenedCount,
              st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
              st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
              st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
               array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
               array (t := i8) st0.pCurAssign curBs ⋆ R)) m1 := by
            let cert1 : BwenCertOutStruct := { st0.cert with tmp_lo := lo1, tmp_hi := hi1 }
            have h1 : (BwenL0CardStateMem stPtr { st0 with cert := cert1 } ⋆
                (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                 array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
                 array (t := i8) st0.pCurAssign curBs ⋆ R)) m1 := by
              rw [LeafDualMathComp.cardStateMem_split_cert,
                LeafDualMathComp.bwenCertOutMem_split_tmp]
              dsimp only [cert1]; exact sep_cast hm1 (by sep_perm)
            unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at h1
            simp only [List.cons_append, List.nil_append] at h1; exact h1
          clear hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              have hm1Norm :
                  (cell64 (stPtr + 32#64) lo1 ⋆ cell64 (stPtr + 40#64) hi1 ⋆
                    array64 st0.pThetaCand thetaWs ⋆
                    (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi,
                       st0.cert.rad_hi] ⋆
                     array64 (stPtr + 48#64) [st0.cert.certified, st0.cert.screenedCount,
                       st0.cert.errCode] ⋆
                     array64 (stPtr + 72#64)
                       [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                        st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
                        st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
                     ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                     array64 st0.pCjBuf cjWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R)) m1 := by
                let cert1 : BwenCertOutStruct := { st0.cert with tmp_lo := lo1, tmp_hi := hi1 }
                have h1 : (BwenL0CardStateMem stPtr { st0 with cert := cert1 } ⋆
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                     array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
                     array (t := i8) st0.pCurAssign curBs ⋆ R)) m1 := by
                  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
                  simp only [List.cons_append, List.nil_append]; exact hm1Cell
                rw [LeafDualMathComp.cardStateMem_split_cert,
                  LeafDualMathComp.bwenCertOutMem_split_tmp] at h1
                dsimp only [cert1] at h1; exact sep_cast h1 (by sep_perm)
              clear hm1Cell
              refine head_wp_call
                (vs := (st0.pThetaCand, ps.n, stPtr + 32#64, stPtr + 40#64, ())) rfl
                (hNorm (st0.pThetaCand, ps.n, stPtr + 32#64, stPtr + 40#64, ()) m1 _ X
                  ⟨thetaWs, lo1, hi1, _, M_rh, hm1Norm,
                    by rw [hPn]; exact hthetaLen, by rw [hPn]; exact P.hn.1,
                    by rw [hPn]; exact P.hn.2, hMrNN, by rw [hPn]; exact hNormBd,
                    fun i => hThetaBd ⟨i.val, by omega⟩,
                    fun lo2 hi2 m2 hm2 _ hhi2F _ _ hhi2Lo hhi2Hi => ?_⟩)
              rw [normSq_congr_dim hPn thetaWs] at hhi2Lo hhi2Hi
              rw [hPn] at hhi2Hi
              let cert2 : BwenCertOutStruct := { st0.cert with tmp_lo := lo2, tmp_hi := hi2 }
              have hm2Pack : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                  BwenL0CardStateMem stPtr { st0 with cert := cert2 } ⋆
                  array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
                  array (t := i8) st0.pCurAssign curBs ⋆ R) m2 := by
                rw [LeafDualMathComp.cardStateMem_split_cert,
                  LeafDualMathComp.bwenCertOutMem_split_tmp]
                dsimp only [cert2]
                exact sep_cast hm2 (by sep_perm)
              have hm2Exp :
                  (array64 stPtr [cert2.D_lo, cert2.P_hi, cert2.gap_hi, cert2.rad_hi, cert2.tmp_lo,
                      cert2.tmp_hi, cert2.certified, cert2.screenedCount, cert2.errCode,
                      st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                      st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
                      st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
                    array64 lam0Ptr lam0Ws ⋆ array64 st0.pCjBuf cjWs ⋆
                    array (t := i8) st0.pCurAssign curBs ⋆
                    (ProbMem probPtr ps pb ⋆ array64 st0.pThetaCand thetaWs ⋆ R)) m2 := by
                unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
                  at hm2Pack
                simp only [List.cons_append, List.nil_append] at hm2Pack
                exact sep_cast hm2Pack (by sep_perm)
              have hFit := dualFitK_ub (K := kBV.toNat) Rg hPpMax hkLe
                (fun i => (hThetaBd i).2)
                (by dsimp only [M_rh] at hlo1Lo
                    change dot P.y _ - _ - _ ≤ _; grind) hlo1Hi hhi2Lo
                (by dsimp only [M_rh] at hhi2Hi; grind)
              have hHalfF : f64IsFinite 0x3FE0000000000000#64 = true := by decide
              have hHalfV : f64ValRat 0x3FE0000000000000#64 = 1 / 2 := f64ValRat_half
              clear hm2 hm2Pack
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call (vs := (0x3FE0000000000000#64, hi2, ())) rfl
                    (hMulHi (0x3FE0000000000000#64, hi2, ()) m2 _ X
                      ⟨hHalfF, hhi2F, by rw [hHalfV]; exact hFit.1,
                        fun halfTt hhalfF hhalfGe hhalfLe => ?_⟩)
                  rw [hHalfV] at hhalfGe hhalfLe
                  have hFit2 := hFit.2 halfTt hhalfGe hhalfLe
                  refine head_wp_call (vs := (lo1, halfTt, ())) rfl
                    (hSubLo (lo1, halfTt, ()) m2 _ X
                      ⟨hlo1F, hhalfF, hFit2.1, fun dualFitLo hdfF hdfGe hdfLe => ?_⟩)
                  have ⟨hdfUb, hdfLo⟩ := hFit2.2 dualFitLo hdfGe hdfLe
                  have hdfNotBad := (f64IsFinite_iff_expMask dualFitLo).mp hdfF
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      exact card_ndl_k_loop_wp Γ hAddLo hAddHi hSubLo hMulHi rfl hVal hMl0NN
                        hMl0200 hMl0Bd hlamLen hcjLen hcurLen hkLe hk1LeK hLeaf hlamVal hThetaBd
                        hConj hConjTight hdfF hdfUb hdfLo hm2Exp hQ

#assert_std3 bwen_l0_card_compute_conj_k_comp_wp
#assert_std3 bwen_l0_card_node_dual_lower_k_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedDualComp
