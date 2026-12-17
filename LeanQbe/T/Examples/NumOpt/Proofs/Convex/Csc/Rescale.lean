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

/-! ## 1. Pure Index-Step Helpers & `bwen_csc_sgl_bisect_alpha_wp` -/

private theorem effNg_le_maxDim (P : UnifiedProb) : P.effNg ≤ bwenMaxDim := by
  unfold UnifiedProb.effNg; split
  · exact Nat.le_trans P.hp.1 P.hp.2
  · exact Nat.le_trans P.hng P.hp.2

private theorem step64_bv {i b : BitVec 64} (hlt : i.toNat < b.toNat)
    (hb : b.toNat ≤ bwenMaxDim) :
    b.toNat - (i + 1).toNat < b.toNat - i.toNat ∧ (i + 1).toNat ≤ b.toNat := by
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (Nat.lt_of_le_of_lt (Nat.le_trans hlt hb) (by decide))
  exact ⟨hi1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), hi1 ▸ hlt⟩

private theorem step64_nat {i : BitVec 64} {n : Nat} (hlt : i.toNat < n)
    (hn : n ≤ bwenMaxDim) :
    n - (i + 1).toNat < n - i.toNat ∧ (i + 1).toNat ≤ n := by
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (Nat.lt_of_le_of_lt (Nat.le_trans hlt hn) (by decide))
  exact ⟨hi1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), hi1 ▸ hlt⟩

private theorem step32_nat {x : BitVec 32} {b : Nat} (hlt : x.toNat < b) (hb : b ≤ 100) :
    b - (x + 1).toNat < b - x.toNat ∧ (x + 1).toNat ≤ b := by
  have hx1 : (x + 1).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hlt hb) (by decide))]
  exact ⟨hx1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), hx1 ▸ hlt⟩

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
  unfold Shield; exact fperm% hm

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
  unfold Shield; exact fperm% hm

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
  dsimp only [Func.wp, bwen_csc_sgl_bisect_alpha_body]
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
                (i := g.toNat) (j := g.toNat) hG.1 rfl]; exact hG.2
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
                    (i := g.toNat + 1) (j := g.toNat + 1) hG.1 rfl]; exact hG.2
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
              have hg01 : g0.toNat ≤ g1.toNat := hg0Eq ▸ hg1Eq ▸ Nat.le_of_lt hg0Lt1
              have hg1p : g1.toNat ≤ P.p := hg1Eq ▸ hg1LeP
              have hg1M : g1.toNat ≤ bwenMaxDim := Nat.le_trans hg1p hpM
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
                            have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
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
                                    · tactic => exact (step64_bv hjLt hg1M).1
                                    · tactic => exact ⟨(step64_bv hjLt hg1M).2, out1, hm1⟩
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
                                                have hjp : j2.toNat < P.p :=
                                                  Nat.lt_of_lt_of_le hj2Lt hg1p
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
                                                      · tactic => exact (step64_bv hj2Lt hg1M).1
                                                      · tactic =>
                                                          exact ⟨(step64_bv hj2Lt hg1M).2,
                                                            out3, hm3⟩
                                                    · fsteps
                                                  · fsteps
                                            · fjoin_same
                                              · fsteps_nogrp
                                                · tactic =>
                                                    exact (step32_nat (by assumption)
                                                      (by decide)).1
                                                · tactic =>
                                                    exact ⟨(step32_nat (by assumption)
                                                      (by decide)).2, out2, hm2⟩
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
  unfold Shield; exact fperm% hm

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
  unfold Shield; exact fperm% hm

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
  exact fperm% hm

private theorem rescale_dual_call_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec)
    {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs rWs thL : List (BitVec 64)} {outF : BwenCertOutStruct} {R : Mem 64 → Prop}
    {ml : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, betaPtr, thetaOutPtr, outPtr, ()))
    (hmL : CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thL outF R ml)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaPtr ≠ 0#64 → betaWs.length = P.p)
    (hthL : thL.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thL out' R m' →
      (ok = true → f64IsFinite out'.D_lo = true ∧
        (∀ i : Fin P.n, f64IsFinite (thL.getD i.val 0#64) = true) ∧
        let θ : RVec P.n := fun i => f64ValRat (thL.getD i.val 0#64)
        ∃ C : Fin P.effNg → Rat,
          f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
          ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "bwen_csc_dual_lower" args k) ml := by
  unfold CscRescaleMem at hmL
  refine head_wp_call hargs (hDual _ ml _ X ⟨ps, pb, M, P, betaWs, thL, outF,
    array64 rPtr rWs ⋆ R, fperm% hmL, hVal, hbetaL, hthL, fun ok out' m' hEq hok => ?_⟩)
  exact hk ok out' m' (by unfold CscRescaleMem; exact fperm% hEq.2.2.2.2.2) hok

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
  dsimp only [cscRescaleRetrySub]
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
      · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
      · tactic =>
          rename_i pk _ hpk hm'
          exact ⟨(step64_nat (hPn ▸ by assumption) hnM).2, pk, hpk.trans hthL,
            rescale_of_hdr (fperm% hm')⟩
      · ftactic =>
          refine rescale_dual_call_wp hDual rfl hmL hVal hbetaL hthL fun ok out' m' hm' hok => ?_
          sym => fsteps; tactic => exact hQ ok thL out' m' hthL hm' hok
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
          refine rescale_dual_call_wp hDual rfl hmR hVal hbetaL hthRL fun ok out1 m1 hm1 hok => ?_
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
                    · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
                    · tactic =>
                        rename_i pk _ hpk hm'
                        exact ⟨(step64_nat (hPn ▸ by assumption) hnM).2, pk, hpk.trans hthSL,
                          rescale_of_hdr (fperm% hm')⟩
                    · tactic => exact (step32_nat (by assumption) (by decide)).1
                    · tactic =>
                        exact ⟨(step32_nat (by assumption) (by decide)).2, thS, out1, hthSL, hmS⟩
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
  dsimp only [cscRescaleScaleSub]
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
                    · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
                    · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).2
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
    · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
    · tactic =>
        rename_i pk _ hpk hm'
        exact ⟨(step64_nat (hPn ▸ by assumption) hnM).2, pk, hpk.trans hthSL,
          rescale_of_hdr (fperm% hm')⟩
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
  dsimp only [cscRescaleAlphaLoopSub]
  have hPn := hVal.hn; have hnM := P.hn.2; have hpM := P.hp.2
  have hyL := hVal.hyL; have hlpL := hVal.hlpL; have hlnL := hVal.hlnL
  have hrhoL := hVal.hrhoL; have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hEffM : P.effNg ≤ bwenMaxDim := effNg_le_maxDim P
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
        have hgLt : g.toNat < P.effNg :=
          Nat.lt_of_lt_of_eq (show g.toNat < ng.toNat from by assumption) hngEq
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
                            have hg01 : g0.toNat ≤ g1.toNat := hg0Eq ▸ hg1Eq ▸ Nat.le_of_lt hg0Lt1
                            have hg1p : g1.toNat ≤ P.p := hg1Eq ▸ hg1LeP
                            have hg1M : g1.toNat ≤ bwenMaxDim := Nat.le_trans hg1p hpM
                            fjoin (fun _ mG => ∃ outG,
                                CscRescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb
                                  betaWs rWs thetaWs outG R mG)
                            · rename_i mG outG hmG
                              sym =>
                                fsteps_nogrp
                                · tactic => exact (step64_nat hgLt hEffM).1
                                · tactic => exact ⟨(step64_nat hgLt hEffM).2, outG, hmG⟩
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
                                            · tactic => exact (step64_bv (by assumption) hg1M).1
                                            · tactic =>
                                                exact ⟨(step64_bv (by assumption) hg1M).2,
                                                  outN, hmN⟩
                                        · sym =>
                                            fsteps_nogrp
                                            · fjoin0_same
                                              · ftactic =>
                                                  have hjLt : j.toNat < g1.toNat := by assumption
                                                  have hjp : j.toNat < P.p :=
                                                    Nat.lt_of_lt_of_le hjLt hg1p
                                                  unfold CscRescaleMem at hmJ
                                                  refine head_wp_call
                                                    (vs := (probPtr, j, thetaOutPtr, uOverDenHi,
                                                      outPtr, ())) rfl
                                                    (hDot (probPtr, j, thetaOutPtr, uOverDenHi,
                                                      outPtr, ()) mJ _ X ⟨ps, pb, M, P, thetaWs,
                                                      outJ,
                                                      (if betaPtr = 0#64 then emp
                                                       else array64 betaPtr betaWs) ⋆
                                                        array64 rPtr rWs ⋆ R,
                                                      fperm% hmJ, hVal, hthetaL, hjp,
                                                      fun ok out1 m1 hEq _ => ?_⟩)
                                                  have hm1 : CscRescaleMem probPtr betaPtr rPtr
                                                      thetaOutPtr outPtr ps pb betaWs rWs thetaWs
                                                      out1 R m1 := by
                                                    unfold CscRescaleMem
                                                    exact fperm% hEq.2.2.2.2.2.2.2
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
                                            have hmLP := hmL; unfold CscRescaleMem at hmLP
                                            refine head_wp_call (vs := (probPtr, g0, g1, ())) rfl
                                              (hPure (probPtr, g0, g1, ()) ml _ X
                                                ⟨ps, pb, M, P,
                                                  (if betaPtr = 0#64 then emp
                                                   else array64 betaPtr betaWs) ⋆
                                                    array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
                                                    BwenCertOutMem outPtr outL ⋆ R,
                                                  fperm% hmLP,
                                                  hVal, hg01, hg1p, fun isPure _ => ?_⟩)
                                            cases isPure
                                            · sym => fsteps_nogrp; tactic => exact ⟨outL, hmL⟩
                                            · sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine head_wp_call
                                                    (vs := (probPtr, g, thetaOutPtr, alpha,
                                                      outPtr, ())) rfl
                                                    (hBisect (probPtr, g, thetaOutPtr, alpha,
                                                      outPtr, ()) ml _ X ⟨ps, pb, M, P, thetaWs,
                                                      outL,
                                                      (if betaPtr = 0#64 then emp
                                                       else array64 betaPtr betaWs) ⋆
                                                        array64 rPtr rWs ⋆ R,
                                                      fperm% hmLP,
                                                      hVal, hgLt, hthetaL,
                                                      fun aOut out1 m1 hm1 => ?_⟩)
                                                  have hm1' : CscRescaleMem probPtr betaPtr rPtr
                                                      thetaOutPtr outPtr ps pb betaWs rWs thetaWs
                                                      out1 R m1 := by
                                                    unfold CscRescaleMem; exact fperm% hm1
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
                        (i := g.toNat + 1) (j := g.toNat + 1) hG.1 rfl]; exact hG.2
        · by_cases hng0 : ps.nGroups = 0#64
          · sym => fsteps; tactic => exact (cscValid_grp_g0 hVal hgLt).1 hng0
          · have hG := (cscValid_grp_g0 hVal hgLt).2 hng0
            have hmG := rescale_view_grp hmL hng0; clear hUL
            sym =>
              fsteps
              tactic =>
                rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32
                  (i := g.toNat) (j := g.toNat) hG.1 rfl]; exact hG.2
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
  dsimp only [Func.wp, bwen_csc_rescale_dual_body]
  have hPn := hVal.hn; have hPp := hVal.hp; have hPng := hVal.hng
  have hnM := P.hn.2; have hpM := P.hp.2
  have hrhoL := hVal.hrhoL; have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hEffM : P.effNg ≤ bwenMaxDim := effNg_le_maxDim P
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
        · tactic => exact (step64_nat (hPn ▸ by assumption) hnM).1
        · tactic =>
            rename_i pk _ hpk hm'
            exact ⟨(step64_nat (hPn ▸ by assumption) hnM).2, pk, hpk.trans hthL,
              rescale_of_hdr (fperm% hm')⟩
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
                        have hjLt : j.toNat < P.p := hPp ▸ by assumption
                        fjoin0_same
                        · fjoin0_same
                          · sym =>
                              fsteps_nogrp
                              · tactic => exact (step64_nat hjLt hpM).1
                              · tactic => exact (step64_nat hjLt hpM).2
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
                                have hgLt : g.toNat < P.effNg :=
                                  Nat.lt_of_lt_of_eq
                                    (show g.toNat < ng.toNat from by assumption) hngEq
                                fjoin_same
                                · sym =>
                                    fsteps_nogrp
                                    · tactic => exact (step64_nat hgLt hEffM).1
                                    · tactic => exact (step64_nat hgLt hEffM).2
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
