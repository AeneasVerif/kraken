/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Csc.Rescale`: WP Proofs for `bwen_csc_sgl_bisect_alpha` & `bwen_csc_rescale_dual`

Verifies memory safety, termination, and duality soundness (via `bwen_csc_dual_lower`) for:
1. `bwen_csc_sgl_bisect_alpha_wp` (`bwen_csc_checker.h:839-903`).
2. `bwen_csc_rescale_dual_wp` (`bwen_csc_checker.h:906-1041`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Csc.Rescale

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. `bwen_csc_sgl_bisect_alpha_wp` -/

private def BisectMem (probPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  CscProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private theorem bisect_view_hdr {probPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : BisectMem probPtr thetaPtr outPtr ps pb thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx, ps.pVals, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
        outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
      Shield (array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
        array64 ps.pVals pb.valsWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 thetaPtr thetaWs ⋆ R)) m := by
  unfold BisectMem CscProbMem BwenCscProbMem BwenCscProbStruct.toWords
    BwenCertOutMem BwenCertOutStruct.toWords at hm
  unfold Shield; exact sep_cast hm (by ac_rfl)

private theorem bisect_view_grp {probPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : BisectMem probPtr thetaPtr outPtr ps pb thetaWs outL R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx, ps.pVals, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      Shield (array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
        array64 ps.pVals pb.valsWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold BisectMem CscProbMem BwenCscProbMem BwenCscProbStruct.toWords at hm
  simp only [hne, ↓reduceIte] at hm
  unfold Shield; exact sep_cast hm (by ac_rfl)

private theorem bisect_dot_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    {probPtr thetaPtr outPtr j uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, f64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hm : BisectMem probPtr thetaPtr outPtr ps pb thetaWs outL R m)
    (hargs : vals args = (probPtr, j, thetaPtr, uOverDenHi, outPtr, ()))
    (hVal : ValidatedCscProb ps pb M P) (hthetaL : thetaWs.length = P.n)
    (hjp : j.toNat < P.p)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      BisectMem probPtr thetaPtr outPtr ps pb thetaWs out' R m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "bwen_csc_dot_col" args k) m :=
  head_wp_call hargs (hDot _ m _ X ⟨ps, pb, M, P, thetaWs, outL, R, hm, hVal, hthetaL, hjp,
    fun ok out' m' hEq _ => hk ok out' m' hEq.2.2.2.2.2.2.2⟩)

public theorem bwen_csc_sgl_bisect_alpha_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec) :
    ∀ xs m Q X, bwenCscSglBisectAlphaSpec xs m Q X →
      Func.wp Γ bwen_csc_sgl_bisect_alpha_body xs m Q X := by
  rintro ⟨probPtr, g, thetaPtr, curAlpha, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, M, P, thetaWs, out0, R, hm, hVal, hg, hthetaL, hQ⟩
  unfold Func.wp bwen_csc_sgl_bisect_alpha_body
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hpM := P.hp.2; have hlpL := hVal.hlpL; have hlnL := hVal.hlnL
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hm0 : BisectMem probPtr thetaPtr outPtr ps pb thetaWs out0 R mem := hm
  clear hm
  have hRet : ∀ (a : BitVec 64) (outL : BwenCertOutStruct) (mL : Mem 64),
      BisectMem probPtr thetaPtr outPtr ps pb thetaWs outL R mL → Q (a, ()) mL :=
    fun a outL mL h => hQ a outL mL h
  have hU0 := bisect_view_hdr hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      fjoin_same (fun (g0 : BitVec 64) => g0.toNat = P.g0 gF)
      rotate_left
      · by_cases hng0 : ps.nGroups = 0#64
        · sym => fsteps; tactic => exact (cscValid_grp_g0 hVal hg).1 hng0
        · have hG := (cscValid_grp_g0 hVal hg).2 hng0
          have hmG := bisect_view_grp hm0 hng0; clear hU0
          sym =>
            fsteps
            tactic =>
              rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32
                (i := g.toNat) (j := g.toNat) (by omega) rfl]; exact hG.2
      rename_i g0 hg0Eq
      sym =>
        fsteps_nogrp
        ftactic =>
          fjoin_same (fun (g1 : BitVec 64) => g1.toNat = P.g1 gF)
          rotate_left
          · by_cases hng0 : ps.nGroups = 0#64
            · sym => fsteps; tactic => exact (cscValid_grp_g1 hVal hg).1 hng0
            · have hG := (cscValid_grp_g1 hVal hg).2 hng0
              have hmG := bisect_view_grp hm0 hng0; clear hU0
              sym =>
                fsteps
                tactic =>
                  rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32
                    (i := g.toNat + 1) (j := g.toNat + 1) (by omega) rfl]; exact hG.2
          rename_i g1 hg1Eq
          sym =>
            fsteps_nogrp
            ftactic =>
              fjoin_same (fun (_ : BitVec 64) => True)
              rotate_left
              · by_cases hng0 : ps.nGroups = 0#64
                · sym => fsteps; tactic => trivial
                · have hG := (cscValid_grp_kind_w hVal hg).2 hng0
                  have hmG := bisect_view_grp hm0 hng0; clear hU0
                  sym => fsteps; tactic => trivial
              rename_i gw _
              have hg01 : g0.toNat ≤ g1.toNat := by omega
              have hg1p : g1.toNat ≤ P.p := by omega
              sym =>
                fsteps_nogrp; fcall hMulHi; fsteps_nogrp; fcall hMulHi; fsteps_nogrp; fcall hSubLo
                fsteps_nogrp
                · fcall hDivHi; rename_i uOverDenHi _
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_loop_inv (ts := [f64, .bool, i64])
                        (fun (_, _, j, ()) ml => j.toNat ≤ g1.toNat ∧
                          ∃ outL, BisectMem probPtr thetaPtr outPtr ps pb thetaWs outL R ml)
                        (fun (_, _, j, ()) _ => g1.toNat - j.toNat)
                        (fun J1 hJ1 => by sym => fsteps_nogrp; tactic => exact ⟨hg01, out0, hm0⟩)
                        (fun J1 (sqHi, anyLam, j, ()) ml ⟨hjLe, outL, hmL⟩ ih1 => ?_)
                      clear hm0 hU0
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hjLt : j.toNat < g1.toNat := by assumption
                            have hjp : j.toNat < P.p := by omega
                            refine bisect_dot_wp hDot hmL rfl hVal hthetaL hjp
                              fun ok out1 m1 hm1 => ?_
                            cases ok
                            · sym => fsteps_nogrp; tactic => exact hRet _ out1 m1 hm1
                            have hU1 := bisect_view_hdr hm1
                            sym =>
                              fsteps_nogrp
                              fjoin_same
                              · fsteps_nogrp; fcall hSubHi; fsteps_nogrp; fcall hSubHi
                                fsteps_nogrp
                                fjoin_same
                                · fsteps_nogrp
                                  fjoin_same
                                  · fsteps_nogrp; fcall hMulHi; fsteps_nogrp; fcall hAddHi
                                    fsteps_nogrp
                                    · tactic =>
                                        rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]
                                        omega
                                    · tactic =>
                                        have hj1 := bv64_add1_toNat j
                                          (by unfold bwenMaxDim at hpM; omega)
                                        exact ⟨by rw [hj1]; omega, out1, hm1⟩
                                  · fsteps
                                · fsteps
                              · fsteps
                        · fcall hSqrtHi
                          fsteps_nogrp
                          · tactic => exact hRet _ outL ml hmL
                          · tactic => exact hRet _ outL ml hmL
                          · fcall hDivLo; fsteps_nogrp; fcall hDn
                            fsteps_nogrp
                            fjoin_same
                            · fsteps_nogrp
                              · tactic => exact hRet _ outL ml hmL
                              · ftactic =>
                                  fjoin (fun (_, _, _, _, ()) mB =>
                                    ∃ outB,
                                      BisectMem probPtr thetaPtr outPtr ps pb thetaWs outB R mB)
                                  · rename_i mB outB hmB
                                    sym =>
                                      fsteps_nogrp; fcall hDn; fsteps
                                      tactic => exact hRet _ outB mB hmB
                                  · refine wp_loop_inv (ts := [i64, f64, f64, i32])
                                      (fun (_, _, _, it, ()) mI => it.toNat ≤ 52 ∧
                                        ∃ outI, BisectMem probPtr thetaPtr outPtr ps pb thetaWs
                                          outI R mI)
                                      (fun (_, _, _, it, ()) _ => 52 - it.toNat)
                                      (fun Ji hJi => by
                                        sym =>
                                          fsteps_nogrp
                                          tactic => exact ⟨outL, hmL⟩)
                                      (fun Ji (jI, aLoI, aHiI, it, ()) mI ⟨hitLe, outI, hmI⟩
                                        ihI => ?_)
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => exact ⟨outI, hmI⟩
                                      · tactic => exact ⟨outI, hmI⟩
                                      · ftactic =>
                                          refine wp_loop_inv (ts := [i64, f64])
                                            (fun (j2, _, ()) m2 => j2.toNat ≤ g1.toNat ∧
                                              ∃ out2, BisectMem probPtr thetaPtr outPtr ps pb
                                                thetaWs out2 R m2)
                                            (fun (j2, _, ()) _ => g1.toNat - j2.toNat)
                                            (fun J2 hJ2 => by
                                              sym =>
                                                fsteps_nogrp
                                                tactic => exact ⟨hg01, outI, hmI⟩)
                                            (fun J2 (j2, mSq, ()) m2 ⟨hj2Le, out2, hm2⟩ ih2 => ?_)
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hj2Lt : j2.toNat < g1.toNat := by assumption
                                                have hjp : j2.toNat < P.p := by omega
                                                refine bisect_dot_wp hDot hm2 rfl hVal hthetaL hjp
                                                  fun ok out3 m3 hm3 => ?_
                                                cases ok
                                                · sym =>
                                                    fsteps_nogrp
                                                    tactic => exact hRet _ out3 m3 hm3
                                                have hU3 := bisect_view_hdr hm3
                                                sym =>
                                                  fsteps_nogrp; fcall hMulHi; fsteps_nogrp
                                                  fcall hMulLo; fsteps_nogrp; fcall hSubHi
                                                  fsteps_nogrp; fcall hSubHi; fsteps_nogrp
                                                  fjoin_same
                                                  · fsteps_nogrp
                                                    fjoin_same
                                                    · fsteps_nogrp; fcall hMulHi; fsteps_nogrp
                                                      fcall hAddHi; fsteps_nogrp
                                                      · tactic =>
                                                          rw [bv64_add1_toNat j2
                                                            (by unfold bwenMaxDim at hpM; omega)]
                                                          omega
                                                      · tactic =>
                                                          have hj1 := bv64_add1_toNat j2
                                                            (by unfold bwenMaxDim at hpM; omega)
                                                          exact ⟨by rw [hj1]; omega, out3, hm3⟩
                                                    · fsteps
                                                  · fsteps
                                            · fjoin_same
                                              · fsteps_nogrp
                                                · tactic =>
                                                    have hitLt : it.toNat < 52 := by assumption
                                                    have hit1 : (it + 1).toNat = it.toNat + 1 :=
                                                      by bv_omega
                                                    rw [hit1]; omega
                                                · tactic =>
                                                    have hitLt : it.toNat < 52 := by assumption
                                                    have hit1 : (it + 1).toNat = it.toNat + 1 :=
                                                      by bv_omega
                                                    exact ⟨by rw [hit1]; omega, out2, hm2⟩
                                              · fcall hSqrtHi; fsteps
                                      · tactic => exact ⟨outI, hmI⟩
                              · fcall hDn; fsteps; tactic => exact hRet _ outL ml hmL
                            · fsteps
                          · tactic => exact hRet _ outL ml hmL
                  · tactic => exact hRet _ out0 mem hm0
                · tactic => exact hRet _ out0 mem hm0
                · tactic => exact hRet _ out0 mem hm0

/-! ## 2. `bwen_csc_rescale_dual_wp` -/

private def CscRescaleMem (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (betaWs rWs thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  CscProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
  array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private def CscRescaleInv (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (P : UnifiedProb)
    (betaWs rWs : List (BitVec 64)) (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (thetaWsL : List (BitVec 64)) (outL : BwenCertOutStruct),
    thetaWsL.length = P.n ∧
    CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWsL outL R ml

private theorem rescale_view_hdr {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx, ps.pVals, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
      array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
        outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
      Shield (array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
        array64 ps.pVals pb.valsWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ R)) m := by
  unfold CscRescaleMem CscProbMem BwenCscProbMem BwenCscProbStruct.toWords
    BwenCertOutMem BwenCertOutStruct.toWords at hm
  unfold Shield; exact sep_cast hm (by ac_rfl)

private theorem rescale_view_grp {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx, ps.pVals, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      Shield (array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
        array64 ps.pVals pb.valsWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold CscRescaleMem CscProbMem BwenCscProbMem BwenCscProbStruct.toWords at hm
  simp only [hne, ↓reduceIte] at hm
  unfold Shield; exact sep_cast hm (by ac_rfl)

private theorem rescale_of_hdr {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx, ps.pVals, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆
      array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
        outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
      Shield (array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
        array64 ps.pVals pb.valsWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ R)) m) :
    CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  unfold Shield at hm
  unfold CscRescaleMem CscProbMem BwenCscProbMem BwenCscProbStruct.toWords
    BwenCertOutMem BwenCertOutStruct.toWords
  exact sep_cast hm (by ac_rfl)

private c0_subexpr! cscRescaleAlphaLoopSub from bwen_csc_rescale_dual_body at
  [to_group, body 0, to_jnz, jnzF,
   to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! cscRescaleScaleSub from cscRescaleAlphaLoopSub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! cscRescaleRetrySub from cscRescaleScaleSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzF]

private theorem csc_rescale_retry_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr rPtr thetaOutPtr outPtr i0 : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaPtr ≠ 0#64 → betaWs.length = P.p)
    (hthetaL : thetaWs.length = P.n)
    (hm : CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 R mem)
    (hQ : ∀ (ok : Bool) (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      thetaWs'.length = P.n →
      CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' out' R m' →
      (ok = true → f64IsFinite out'.D_lo = true ∧
        (∀ i : Fin P.n, f64IsFinite (thetaWs'.getD i.val 0#64) = true) ∧
        let θ : RVec P.n := fun i => f64ValRat (thetaWs'.getD i.val 0#64)
        ∃ C : Fin P.effNg → Rat,
          f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
          ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) → Q (ok, ()) m') :
    wp Γ Q X (cscRescaleRetrySub probPtr betaPtr thetaOutPtr outPtr ps.n i0) mem := by
  unfold cscRescaleRetrySub
  have hnM := P.hn.2; have hPn := hVal.hn
  fjoin (fun _ mF => CscRescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P betaWs rWs R mF)
  · rename_i mF hF
    rcases hF with ⟨thF, outF, hthFL, hmF⟩
    refine wp_loop_inv (ts := [i64])
      (fun (i, ()) ml => i.toNat ≤ P.n ∧
        ∃ thL, thL.length = P.n ∧
          CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thL outF R ml)
      (fun (i, ()) _ => P.n - i.toNat)
      (fun Jz hJz => by sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, thF, hthFL, hmF⟩)
      (fun Jz (i, ()) ml ⟨hiLe, thL, hthL, hmL⟩ ihZ => ?_)
    have hUL := rescale_view_hdr hmL
    sym =>
      fsteps_nogrp
      · tactic =>
          have hiLt : i.toNat < P.n := by omega
          rw [bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)]; omega
      · tactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
          refine ⟨by rw [hi1]; omega, thL.set i.toNat 0#64, by simp [hthL],
            rescale_of_hdr (by framecalc)⟩
      · ftactic =>
          refine head_wp_call (vs := (probPtr, betaPtr, thetaOutPtr, outPtr, ())) rfl
            (hDual (probPtr, betaPtr, thetaOutPtr, outPtr, ()) ml _ X
              ⟨ps, pb, M, P, betaWs, thL, outF, array64 rPtr rWs ⋆ R,
                by unfold CscRescaleMem at hmL; exact sep_cast hmL (by ac_rfl),
                hVal, hbetaL, hthL, fun ok out' m' hEq hok => ?_⟩)
          sym =>
            fsteps
            tactic =>
              exact hQ ok thL out' m' hthL
                (by unfold CscRescaleMem; exact sep_cast hEq.2.2.2.2.2 (by ac_rfl)) hok
  · refine wp_loop_inv (ts := [i64, i32])
      (fun (_, retry, ()) ml => retry.toNat ≤ 10 ∧
        CscRescaleInv probPtr betaPtr rPtr thetaOutPtr outPtr ps pb P betaWs rWs R ml)
      (fun (_, retry, ()) _ => 10 - retry.toNat)
      (fun Jr hJr => by
        sym =>
          fsteps_nogrp
          tactic => exact ⟨thetaWs, out0, hthetaL, hm⟩)
      (fun Jr (iR, retry, ()) ml ⟨hretLe, thR, outR, hthRL, hmR⟩ ihR => ?_)
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine head_wp_call (vs := (probPtr, betaPtr, thetaOutPtr, outPtr, ())) rfl
            (hDual (probPtr, betaPtr, thetaOutPtr, outPtr, ()) ml _ X
              ⟨ps, pb, M, P, betaWs, thR, outR, array64 rPtr rWs ⋆ R,
                by unfold CscRescaleMem at hmR; exact sep_cast hmR (by ac_rfl),
                hVal, hbetaL, hthRL, fun ok out1 m1 hEq hok => ?_⟩)
          have hm1 : CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
              betaWs rWs thR out1 R m1 := by
            unfold CscRescaleMem; exact sep_cast hEq.2.2.2.2.2 (by ac_rfl)
          cases ok
          · have hU1 := rescale_view_hdr hm1
            sym =>
              fsteps_nogrp
              · tactic => exact ⟨thR, out1, hthRL, hm1⟩
              · fcall hMulHi; fsteps_nogrp; fcall hSubLo
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv (ts := [i64])
                    (fun (i, ()) mS => i.toNat ≤ P.n ∧
                      ∃ thS, thS.length = P.n ∧
                        CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
                          betaWs rWs thS out1 R mS)
                    (fun (i, ()) _ => P.n - i.toNat)
                    (fun Js hJs => by
                      sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, thR, hthRL, hm1⟩)
                    (fun Js (i, ()) mS ⟨hiLe, thS, hthSL, hmS⟩ ihS => ?_)
                  have hUS := rescale_view_hdr hmS
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hiLt : i.toNat < P.n := by omega
                        rw [bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)]; omega
                    · tactic =>
                        have hiLt : i.toNat < P.n := by omega
                        have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
                        refine ⟨by rw [hi1]; omega, thS.set i.toNat r, by simp [hthSL],
                          rescale_of_hdr (by framecalc)⟩
                    · tactic =>
                        have hrLt : retry.toNat < 10 := by assumption
                        have hr1 : (retry + 1).toNat = retry.toNat + 1 := by bv_omega
                        rw [hr1]; omega
                    · tactic =>
                        have hrLt : retry.toNat < 10 := by assumption
                        have hr1 : (retry + 1).toNat = retry.toNat + 1 := by bv_omega
                        exact ⟨by rw [hr1]; omega, thS, out1, hthSL, hmS⟩
          · sym => fsteps; tactic => exact hQ true thR out1 m1 hthRL hm1 hok
      · tactic => exact ⟨thR, outR, hthRL, hmR⟩

private theorem csc_rescale_scale_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr rPtr thetaOutPtr outPtr j0 alpha : BitVec 64} {pureZeroConj : Bool}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {ml : Mem 64}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaPtr ≠ 0#64 → betaWs.length = P.p)
    (hthetaL : thetaWs.length = P.n)
    (hmL : CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R ml)
    (hQ : ∀ (ok : Bool) (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      thetaWs'.length = P.n →
      CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' out' R m' →
      (ok = true → f64IsFinite out'.D_lo = true ∧
        (∀ i : Fin P.n, f64IsFinite (thetaWs'.getD i.val 0#64) = true) ∧
        let θ : RVec P.n := fun i => f64ValRat (thetaWs'.getD i.val 0#64)
        ∃ C : Fin P.effNg → Rat,
          f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
          ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) → Q (ok, ()) m') :
    wp Γ Q X (cscRescaleScaleSub probPtr betaPtr thetaOutPtr outPtr ps.n j0 pureZeroConj alpha)
      ml := by
  unfold cscRescaleScaleSub
  have hPn := hVal.hn; have hnM := P.hn.2; have hyL := hVal.hyL
  have hUL := rescale_view_hdr hmL
  fjoin_same
  rotate_left
  · sym =>
      fsteps_nogrp
      · ftactic =>
          fjoin_same
          rotate_left
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_loop_inv_same (ts := [i64, f64, f64])
                    (fun (i, _, _, ()) => i.toNat ≤ P.n) (fun (i, _, _, ()) => P.n - i.toNat)
                    (fun Jy hJy => by sym => fsteps_nogrp; tactic => exact Nat.zero_le _)
                    (fun Jy (i, yt, tt, ()) hiLe ihY => ?_)
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hiLt : i.toNat < P.n := by omega
                        rw [bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)]; omega
                    · tactic =>
                        have hiLt : i.toNat < P.n := by omega
                        rw [bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)]; omega
                    · fsteps
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) mS => i.toNat ≤ P.n ∧
      ∃ thS, thS.length = P.n ∧
        CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
          betaWs rWs thS outL R mS)
    (fun (i, ()) _ => P.n - i.toNat)
    (fun Js hJs => by sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, ⟨thetaWs, hthetaL, hmL⟩⟩)
    (fun Js (i, ()) mS ⟨hiLe, thS, hthSL, hmS⟩ ihS => ?_)
  have hUS := rescale_view_hdr hmS
  sym =>
    fsteps_nogrp
    · tactic =>
        have hiLt : i.toNat < P.n := by omega
        rw [bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)]; omega
    · tactic =>
        have hiLt : i.toNat < P.n := by omega
        have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
        refine ⟨by rw [hi1]; omega, thS.set i.toNat r, by simp [hthSL],
          rescale_of_hdr (by framecalc)⟩
    · ftactic =>
        fsplit_wp (csc_rescale_retry_wp hSubLo hMulHi hDual hVal hbetaL hthSL hmS hQ)

private theorem csc_rescale_alpha_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr rPtr thetaOutPtr outPtr j0 uOverDenHi jInit ng : BitVec 64}
    {pureZeroConj : Bool}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs rWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hPure : Γ.Has "bwen_csc_group_is_pure" bwenCscGroupIsPureSpec)
    (hBisect : Γ.Has "bwen_csc_sgl_bisect_alpha" bwenCscSglBisectAlphaSpec)
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaPtr ≠ 0#64 → betaWs.length = P.p)
    (hthetaL : thetaWs.length = P.n) (hngEq : ng.toNat = P.effNg)
    (hm : CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 R mem)
    (hQ : ∀ (ok : Bool) (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      thetaWs'.length = P.n →
      CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' out' R m' →
      (ok = true → f64IsFinite out'.D_lo = true ∧
        (∀ i : Fin P.n, f64IsFinite (thetaWs'.getD i.val 0#64) = true) ∧
        let θ : RVec P.n := fun i => f64ValRat (thetaWs'.getD i.val 0#64)
        ∃ C : Fin P.effNg → Rat,
          f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
          ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) → Q (ok, ()) m') :
    wp Γ Q X (cscRescaleAlphaLoopSub probPtr betaPtr thetaOutPtr outPtr ps.n j0 uOverDenHi jInit ng
      pureZeroConj) mem := by
  unfold cscRescaleAlphaLoopSub
  have hPn := hVal.hn; have hnM := P.hn.2; have hpM := P.hp.2
  have hyL := hVal.hyL; have hlpL := hVal.hlpL; have hlnL := hVal.hlnL
  have hrhoL := hVal.hrhoL; have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hEffLt64 : P.effNg < 2 ^ 64 := by
    unfold UnifiedProb.effNg; have := P.hng; unfold bwenMaxDim at hpM; split <;> omega
  refine wp_loop_inv (ts := [i64, i64, f64])
    (fun (_, g, _, ()) ml => g.toNat ≤ P.effNg ∧
      ∃ outL, CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
        betaWs rWs thetaWs outL R ml)
    (fun (_, g, _, ()) _ => P.effNg - g.toNat)
    (fun Jg hJg => by sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, ⟨out0, hm⟩⟩)
    (fun Jg (jL, g, alpha, ()) ml ⟨hgLe, outL, hmL⟩ ihG => ?_)
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgLt : g.toNat < P.effNg := by
          have hlt : g.toNat < ng.toNat := by assumption
          unfold UnifiedProb.effNg; omega
        let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
        have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
        have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
        have hUL := rescale_view_hdr hmL
        fjoin_same (fun (g0 : BitVec 64) => g0.toNat = P.g0 gF)
        · rename_i g0 hg0Eq
          sym =>
            fsteps_nogrp
            ftactic =>
              fjoin_same (fun (g1 : BitVec 64) => g1.toNat = P.g1 gF)
              · rename_i g1 hg1Eq
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    fjoin_same (fun (_ : BitVec 32) => True)
                    · rename_i kd _
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          fjoin_same (fun (_ : BitVec 64) => True)
                          · rename_i gw _
                            have hg01 : g0.toNat ≤ g1.toNat := by omega
                            have hg1p : g1.toNat ≤ P.p := by omega
                            fjoin (fun _ mG => ∃ outG,
                                CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
                                  betaWs rWs thetaWs outG R mG)
                            · rename_i mG outG hmG
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [bv64_add1_toNat g (by omega)]; omega
                                · tactic =>
                                    have hg1 := bv64_add1_toNat g (by omega)
                                    exact ⟨by rw [hg1]; omega, outG, hmG⟩
                            · fjoin0_same
                              · fjoin (fun _ mB => ∃ outB,
                                    CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
                                      betaWs rWs thetaWs outB R mB)
                                · rename_i mB outB hmB; sym => fsteps; tactic => exact ⟨outB, hmB⟩
                                · refine wp_loop_inv (ts := [i64, f64])
                                    (fun (j, _, ()) mJ => j.toNat ≤ g1.toNat ∧
                                      ∃ outJ, CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr
                                        ps pb betaWs rWs thetaWs outJ R mJ)
                                    (fun (j, _, ()) _ => g1.toNat - j.toNat)
                                    (fun Jj hJj => by
                                      sym => fsteps_nogrp; tactic => exact ⟨hg01, ⟨outL, hmL⟩⟩)
                                    (fun Jj (j, alJ, ()) mJ ⟨hjLe, outJ, hmJ⟩ ihJ => ?_)
                                  have hUJ := rescale_view_hdr hmJ
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        fjoin (fun _ mN => ∃ outN,
                                            CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr
                                              ps pb betaWs rWs thetaWs outN R mN)
                                        · rename_i mN outN hmN
                                          sym =>
                                            fsteps_nogrp
                                            · tactic =>
                                                have hjLt : j.toNat < g1.toNat := by assumption
                                                rw [bv64_add1_toNat j
                                                  (by unfold bwenMaxDim at hpM; omega)]; omega
                                            · tactic =>
                                                have hjLt : j.toNat < g1.toNat := by assumption
                                                have hj1 := bv64_add1_toNat j
                                                  (by unfold bwenMaxDim at hpM; omega)
                                                exact ⟨by rw [hj1]; omega, outN, hmN⟩
                                        · sym =>
                                            fsteps_nogrp
                                            · fjoin0_same
                                              · ftactic =>
                                                  have hjLt : j.toNat < g1.toNat := by assumption
                                                  have hjp : j.toNat < P.p := by omega
                                                  refine head_wp_call
                                                    (vs := (probPtr, j, thetaOutPtr, uOverDenHi,
                                                      outPtr, ())) rfl
                                                    (hDot _ mJ _ X ⟨ps, pb, M, P, thetaWs, outJ,
                                                      (if betaPtr = 0#64 then emp
                                                       else array64 betaPtr betaWs) ⋆
                                                        array64 rPtr rWs ⋆ R,
                                                      by unfold CscRescaleMem at hmJ
                                                         exact sep_cast hmJ (by ac_rfl),
                                                      hVal, hthetaL, hjp,
                                                      fun ok out1 m1 hEq _ => ?_⟩)
                                                  have hm1 : CscRescaleMem probPtr betaPtr rPtr
                                                      thetaOutPtr outPtr ps pb betaWs rWs thetaWs
                                                      out1 R m1 := by
                                                    unfold CscRescaleMem
                                                    exact sep_cast hEq.2.2.2.2.2.2.2 (by ac_rfl)
                                                  cases ok
                                                  · sym => fsteps_nogrp; tactic => exact ⟨out1, hm1⟩
                                                  have hU1 := rescale_view_hdr hm1
                                                  sym =>
                                                    fsteps_nogrp
                                                    fjoin_same
                                                    · fsteps_nogrp
                                                      fjoin_same
                                                      · fsteps_nogrp; tactic => exact ⟨out1, hm1⟩
                                                      · fsteps
                                                        fcall hDivLo; fsteps_nogrp
                                                        fcall hDn; fsteps_nogrp
                                                        fcall hDn; fsteps
                                                    · fsteps
                                                      fcall hDivLo; fsteps_nogrp
                                                      fcall hDn; fsteps_nogrp
                                                      fcall hDn; fsteps
                                              · fsteps_nogrp
                                                · tactic => exact ⟨outJ, hmJ⟩
                                            · tactic => exact ⟨outJ, hmJ⟩
                                    · tactic => exact ⟨outJ, hmJ⟩
                              · sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    fjoin (fun _ mG => ∃ outG,
                                        CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
                                          betaWs rWs thetaWs outG R mG)
                                    · rename_i mG outG hmG
                                      sym =>
                                        fsteps
                                        tactic => exact ⟨outG, hmG⟩
                                    · sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine head_wp_call (vs := (probPtr, g0, g1, ())) rfl
                                              (hPure (probPtr, g0, g1, ()) ml _ X
                                                ⟨ps, pb, M, P,
                                                  (if betaPtr = 0#64 then emp
                                                   else array64 betaPtr betaWs) ⋆
                                                    array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
                                                    BwenCertOutMem outPtr outL ⋆ R,
                                                  by unfold CscRescaleMem at hmL
                                                     exact sep_cast hmL (by ac_rfl),
                                                  hVal, hg01, hg1p, fun isPure _ => ?_⟩)
                                            cases isPure
                                            · sym => fsteps_nogrp; tactic => exact ⟨outL, hmL⟩
                                            · sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine head_wp_call
                                                    (vs := (probPtr, g, thetaOutPtr, alpha,
                                                      outPtr, ()))
                                                    rfl
                                                    (hBisect _ ml _ X ⟨ps, pb, M, P, thetaWs, outL,
                                                      (if betaPtr = 0#64 then emp
                                                       else array64 betaPtr betaWs) ⋆
                                                        array64 rPtr rWs ⋆ R,
                                                      by unfold CscRescaleMem at hmL
                                                         exact sep_cast hmL (by ac_rfl),
                                                      hVal, hgLt, hthetaL,
                                                      fun aOut out1 m1 hm1 => ?_⟩)
                                                  have hm1' : CscRescaleMem probPtr betaPtr rPtr
                                                      thetaOutPtr outPtr ps pb betaWs rWs thetaWs
                                                      out1 R m1 := by
                                                    unfold CscRescaleMem
                                                    exact sep_cast hm1 (by ac_rfl)
                                                  sym =>
                                                    fsteps
                                                    · tactic => exact ⟨out1, hm1'⟩
                                                    · tactic => exact ⟨out1, hm1'⟩
                                        · tactic => exact ⟨outL, hmL⟩
                          · by_cases hng0 : ps.nGroups = 0#64
                            · sym => fsteps; tactic => trivial
                            · have hG := (cscValid_grp_kind_w hVal hgLt).2 hng0
                              have hmG := rescale_view_grp hmL hng0; clear hUL
                              sym => fsteps; tactic => trivial
                    · by_cases hng0 : ps.nGroups = 0#64
                      · sym => fsteps; tactic => trivial
                      · have hG := (cscValid_grp_kind_w hVal hgLt).2 hng0
                        have hmG := rescale_view_grp hmL hng0; clear hUL
                        sym => fsteps; tactic => trivial
              · by_cases hng0 : ps.nGroups = 0#64
                · sym => fsteps; tactic => exact (cscValid_grp_g1 hVal hgLt).1 hng0
                · have hG := (cscValid_grp_g1 hVal hgLt).2 hng0
                  have hmG := rescale_view_grp hmL hng0; clear hUL
                  sym =>
                    fsteps
                    tactic =>
                      rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32
                        (i := g.toNat + 1) (j := g.toNat + 1) (by omega) rfl]; exact hG.2
        · by_cases hng0 : ps.nGroups = 0#64
          · sym => fsteps; tactic => exact (cscValid_grp_g0 hVal hgLt).1 hng0
          · have hG := (cscValid_grp_g0 hVal hgLt).2 hng0
            have hmG := rescale_view_grp hmL hng0; clear hUL
            sym =>
              fsteps
              tactic =>
                rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32
                  (i := g.toNat) (j := g.toNat) (by omega) rfl]; exact hG.2
    · ftactic =>
        fsplit_wp (csc_rescale_scale_wp hSubLo hMulHi hDual hVal hbetaL hthetaL hmL hQ)

public theorem bwen_csc_rescale_dual_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hPure : Γ.Has "bwen_csc_group_is_pure" bwenCscGroupIsPureSpec)
    (hBisect : Γ.Has "bwen_csc_sgl_bisect_alpha" bwenCscSglBisectAlphaSpec)
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec) :
    ∀ xs m Q X, bwenCscRescaleDualSpec xs m Q X →
      Func.wp Γ bwen_csc_rescale_dual_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, M, P, betaWs, rWs, thetaWs, out0, R, hm, hVal, hbetaL, hrL, hthetaL, hQ⟩
  unfold Func.wp bwen_csc_rescale_dual_body
  have hPn := hVal.hn; have hPp := hVal.hp; have hPng := hVal.hng
  have hnM := P.hn.2; have hpM := P.hp.2
  have hrhoL := hVal.hrhoL; have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hEffLt64 : P.effNg < 2 ^ 64 := by
    unfold UnifiedProb.effNg; have := P.hng; unfold bwenMaxDim at hpM; split <;> omega
  have hm0 : CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
      betaWs rWs thetaWs out0 R mem := hm
  clear hm
  have hU0 := rescale_view_hdr hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => i.toNat ≤ P.n ∧
          ∃ thL, thL.length = P.n ∧
            CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
              betaWs rWs thL out0 R ml)
        (fun (i, ()) _ => P.n - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, thetaWs, hthetaL, hm0⟩)
        (fun J1 (i, ()) ml ⟨hiLe, thL, hthL, hmL⟩ ih1 => ?_)
      clear hm0 hU0
      have hUL := rescale_view_hdr hmL
      sym =>
        fsteps_nogrp
        · tactic =>
            have hiLt : i.toNat < P.n := by omega
            rw [bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)]; omega
        · tactic =>
            have hiLt : i.toNat < P.n := by omega
            have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
            refine ⟨by rw [hi1]; omega, thL.set i.toNat (rWs[i.toNat]'(by omega)), by simp [hthL],
              rescale_of_hdr (by framecalc)⟩
        · tactic => exact hQ false thL out0 ml hthL hmL (fun h => nomatch h)
        · fcall hMulHi; fsteps_nogrp; fcall hMulHi; fsteps_nogrp; fcall hSubLo
          fsteps_nogrp
          · fcall hDivHi; rename_i uOverDenHi _
            fsteps_nogrp
            · ftactic =>
                fjoin_same
                rotate_left
                · refine wp_loop_inv_same (ts := [i64])
                    (fun (j, ()) => j.toNat ≤ P.p) (fun (j, ()) => P.p - j.toNat)
                    (fun Jp hJp => by sym => fsteps_nogrp; tactic => exact Nat.zero_le _)
                    (fun Jp (j, ()) hjLe ihP => ?_)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : j.toNat < P.p := by omega
                        fjoin0_same
                        · fjoin0_same
                          · sym =>
                              fsteps_nogrp
                              · tactic =>
                                  rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
                              · tactic =>
                                  rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
                          · sym => fsteps
                        · sym => fsteps
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    fjoin_same (fun (ng : BitVec 64) => ng.toNat = P.effNg)
                    rotate_left
                    · sym =>
                        fsteps
                        · tactic =>
                            have hP0 : P.ng = 0 := by
                              rw [← hPng, show ps.nGroups = 0#64 by assumption]; rfl
                            simp [hP0]
                        · tactic =>
                            have hne : ps.nGroups ≠ 0#64 := by assumption
                            have hPne : P.ng ≠ 0 := fun h =>
                              hne (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl))
                            simp only [beq_false_of_ne hPne, Bool.false_eq_true, ↓reduceIte, hPng]
                    rename_i ng hngEq
                    refine wp_loop_inv_same (ts := [.bool, i64])
                      (fun (_, g, ()) => g.toNat ≤ P.effNg) (fun (_, g, ()) => P.effNg - g.toNat)
                      (fun Jg hJg => by sym => fsteps_nogrp; tactic => exact Nat.zero_le _)
                      (fun Jg (pz, g, ()) hgLe ihG => ?_)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        fjoin0_same
                        · fsplit_wp
                            (csc_rescale_alpha_wp hDn hSubLo hMulHi hDivLo hDot hPure hBisect
                            hDual hVal hbetaL hthL hngEq hmL hQ)
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hgLt : g.toNat < P.effNg := by
                                  have hlt : g.toNat < ng.toNat := by assumption
                                  unfold UnifiedProb.effNg; omega
                                fjoin_same
                                · sym =>
                                    fsteps_nogrp
                                    · tactic => rw [bv64_add1_toNat g (by omega)]; omega
                                    · tactic => rw [bv64_add1_toNat g (by omega)]; omega
                                · fjoin_same
                                  rotate_left
                                  · by_cases hng0 : ps.nGroups = 0#64
                                    · sym => fsteps
                                    · have hG := (cscValid_grp_kind_w hVal hgLt).2 hng0
                                      have hmG := rescale_view_grp hmL hng0; clear hUL
                                      sym => fsteps
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      fjoin_same
                                      rotate_left
                                      · by_cases hng0 : ps.nGroups = 0#64
                                        · sym => fsteps
                                        · have hG := (cscValid_grp_kind_w hVal hgLt).2 hng0
                                          have hmG := rescale_view_grp hmL hng0; clear hUL
                                          sym => fsteps
                                      sym => fsteps
            · tactic => exact hQ false thL out0 ml hthL hmL (fun h => nomatch h)
          · tactic => exact hQ false thL out0 ml hthL hmL (fun h => nomatch h)
          · tactic => exact hQ false thL out0 ml hthL hmL (fun h => nomatch h)

#assert_std3 bwen_csc_sgl_bisect_alpha_wp
#assert_std3 bwen_csc_rescale_dual_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Csc.Rescale
