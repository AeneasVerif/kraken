/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.BlockCycleAndPins`: WP Proofs for `block_cycle` & `apply_screen_pins`

Verifies two verified-solver functions of `bwen_verified_solver.h` (`<= std3`, zero `sorry`):
1. `bwen_vsolv_monotone_block_cycle_wp`: delegates `P.ng = 0` directly to
   `bwen_vsolv_monotone_ccd_cycle` (delivering `Tier1CycleProgress`), and verifies memory safety
   and termination of the `P.ng > 0` `refresh_residual` + per-group `sgl`/`elitist` sweep.
2. `bwen_vsolv_apply_screen_pins_wp`: verifies memory safety, termination, and
   `changed = false → sb'.betaWs = sb.betaWs` across the `j < p` pin-application loop.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlockCycleAndPins

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Opaque Views & Column-Slice Framing Helpers -/

private def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

private def BlockPreserved (sb sbL : VsolvBufs) : Prop :=
  sbL.thetaWs = sb.thetaWs ∧ sbL.scrBs = sb.scrBs ∧ sbL.cn2Ws = sb.cn2Ws ∧
  sbL.cnhWs = sb.cnhWs ∧ sbL.gfrobWs = sb.gfrobWs ∧ sbL.w2nWs = sb.w2nWs ∧
  sbL.betaPrevWs = sb.betaPrevWs ∧ sbL.rTmpWs = sb.rTmpWs

private theorem blockPreserved_refl (sb : VsolvBufs) : BlockPreserved sb sb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem col_addr_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjnLt : j.toNat * P.n < 2 ^ 41 := by
    have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]

private theorem col_fit {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega

private theorem vsolv_view_hdrs {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
        st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount,
        st.cert.errCode, st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem BwenVsolvStateMem
    BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords at hm
  simp only [List.cons_append, List.nil_append] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem vsolv_view_grp_kind {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array64 ps.pGroupW pb.gWws ⋆
        VsolvStateMem stPtr st sb ⋆ R)) m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  simp only [hne, ↓reduceIte] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem vsolv_ccd_split {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m) :
    (ProbMem probPtr ps pb ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pR sb.rWs ⋆
      array64 st.pColNorm2 sb.cn2Ws ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNormHi sb.cnhWs ⋆
        array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold VsolvStateMem at hm; exact sep_cast hm (by ac_rfl)

private theorem vsolv_ccd_join {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs' rWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ array64 st.pBeta betaWs' ⋆ array64 st.pR rWs' ⋆
      array64 st.pColNorm2 sb.cn2Ws ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNormHi sb.cnhWs ⋆
        array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R)) m) :
    (ProbMem probPtr ps pb ⋆
      VsolvStateMem stPtr st { sb with betaWs := betaWs', rWs := rWs' } ⋆ R) m := by
  unfold VsolvStateMem; exact sep_cast hm (by ac_rfl)

private theorem vsolv_refr_split {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m) :
    (ProbMem probPtr ps pb ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pR sb.rWs ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold VsolvStateMem at hm; exact sep_cast hm (by ac_rfl)

private theorem vsolv_refr_join {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {rWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pR rWs' ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m) :
    (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st { sb with rWs := rWs' } ⋆ R) m := by
  unfold VsolvStateMem; exact sep_cast hm (by ac_rfl)

private def PinsRest (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (rWsL : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  array64 st.pTheta sb.thetaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
  array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
  array64 st.pR rWsL ⋆ array64 st.pWork2n sb.w2nWs ⋆
  array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
  array64 st.pRTmp sb.rTmpWs ⋆ R

private theorem pins_view_open {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWsL rWsL : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆
      VsolvStateMem stPtr st { sb with betaWs := betaWsL, rWs := rWsL } ⋆ R) m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
        st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount,
        st.cert.errCode, st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      array (t := i8) st.pScreen sb.scrBs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 st.pBeta betaWsL ⋆
      OpaqueFrame (PinsRest ps pb st sb rWsL R)) m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem BwenVsolvStateMem
    BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords at hm
  simp only [List.cons_append, List.nil_append] at hm
  unfold OpaqueFrame PinsRest; exact sep_cast hm (by ac_rfl)

private theorem pins_view_close {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWsL rWsL : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
        st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount,
        st.cert.errCode, st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      array (t := i8) st.pScreen sb.scrBs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 st.pBeta betaWsL ⋆
      OpaqueFrame (PinsRest ps pb st sb rWsL R)) m) :
    (ProbMem probPtr ps pb ⋆
      VsolvStateMem stPtr st { sb with betaWs := betaWsL, rWs := rWsL } ⋆ R) m := by
  unfold OpaqueFrame PinsRest at hm
  unfold ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem BwenVsolvStateMem
    BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords
  simp only [List.cons_append, List.nil_append]
  exact sep_cast hm (by ac_rfl)

private def PinsAxpyRest (probPtr stPtr j : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (betaWsL : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  BwenProbMem probPtr ps ⋆
  array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
  array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
    (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
  array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  BwenVsolvStateMem stPtr st ⋆
  array64 st.pBeta betaWsL ⋆ array64 st.pTheta sb.thetaWs ⋆
  array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
  array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
  array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
  array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R

private theorem pins_axpy_open {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWsL rWsL : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p)
    (hm : (ProbMem probPtr ps pb ⋆
      VsolvStateMem stPtr st { sb with betaWs := betaWsL, rWs := rWsL } ⋆ R) m) :
    (array64 st.pR rWsL ⋆
      array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
      PinsAxpyRest probPtr stPtr j ps pb P st sb betaWsL R) m := by
  rw [col_addr_eq hVal hj]
  unfold ProbMem VsolvStateMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)] at hm
  unfold PinsAxpyRest; exact sep_cast hm (by ac_rfl)

private theorem pins_axpy_from_view {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWsL rWsL : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p)
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
        st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount,
        st.cert.errCode, st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      (array (t := i8) st.pScreen sb.scrBs ⋆
      (array64 ps.pLo pb.loWs ⋆
      (array64 ps.pHi pb.hiWs ⋆
      (array64 st.pBeta betaWsL ⋆
        OpaqueFrame (PinsRest ps pb st sb rWsL R))))))) m) :
    (array64 st.pR rWsL ⋆
      array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
      PinsAxpyRest probPtr stPtr j ps pb P st sb betaWsL R) m :=
  pins_axpy_open hVal hj (pins_view_close (sep_cast hm (by ac_rfl)))

private theorem pins_axpy_close {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWsL rWsL' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p)
    (hm : (array64 st.pR rWsL' ⋆
      array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
      PinsAxpyRest probPtr stPtr j ps pb P st sb betaWsL R) m) :
    (ProbMem probPtr ps pb ⋆
      VsolvStateMem stPtr st { sb with betaWs := betaWsL, rWs := rWsL' } ⋆ R) m := by
  rw [col_addr_eq hVal hj] at hm
  unfold PinsAxpyRest at hm
  unfold ProbMem VsolvStateMem
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)]
  exact sep_cast hm (by ac_rfl)

/-! ## 2. `bwen_vsolv_monotone_block_cycle_wp` -/

set_option maxHeartbeats 600000 in
/-- `bwen_vsolv_monotone_block_cycle` satisfies `bwenVsolvMonotoneBlockCycleSpec`:
for `P.ng = 0` it delegates directly to `bwen_vsolv_monotone_ccd_cycle` (yielding
`Tier1CycleProgress`); for `P.ng > 0` it refreshes the residual and sweeps all `P.effNg` blocks
via `bwen_vsolv_update_group_sgl` / `bwen_vsolv_update_group_elitist`. -/
public theorem bwen_vsolv_monotone_block_cycle_wp (Γ : Env)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hCcd : Γ.Has "bwen_vsolv_monotone_ccd_cycle" bwenVsolvMonotoneCcdCycleSpec)
    (hElit : Γ.Has "bwen_vsolv_update_group_elitist" bwenVsolvUpdateGroupElitistSpec)
    (hSgl : Γ.Has "bwen_vsolv_update_group_sgl" bwenVsolvUpdateGroupSglSpec) :
    ∀ xs m Q X, bwenVsolvMonotoneBlockCycleSpec xs m Q X →
      Func.wp Γ bwen_vsolv_monotone_block_cycle_body xs m Q X := by
  rintro ⟨probPtr, stPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hQ⟩
  unfold Func.wp bwen_vsolv_monotone_block_cycle_body
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hPngLe : P.ng ≤ P.p := P.hng
  have hEffNgLe : P.effNg ≤ bwenMaxDim := by
    unfold UnifiedProb.effNg; have := P.hp.1; split <;> omega
  have hmHdr := vsolv_view_hdrs hm
  sym =>
    fsteps_nogrp
    · -- Branch 1: `prob->n_groups == 0ULL` -> delegate directly to `bwen_vsolv_monotone_ccd_cycle`
      ftactic =>
        refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, st.pColNorm2, ())) rfl
          (hCcd (probPtr, st.pBeta, st.pR, st.pColNorm2, ()) mem _ X
            ⟨ps, pb, P, sb.betaWs, sb.rWs, sb.cn2Ws, _, vsolv_ccd_split hm, hVal,
              hWf.1, hWf.2.2.2.2.2.2.1, hWf.2.2.2.1,
              fun md betaWs' rWs' m' hbL hrL hm' hProg => ?_⟩)
        let sb' : VsolvBufs := { sb with betaWs := betaWs', rWs := rWs' }
        have hWf' : VsolvBufsWf P.n P.p P.ng st sb' := by
          rcases hWf with ⟨_, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩
          exact ⟨hbL, h2, h3, h4, h5, h6, hrL, h8, h9, h10, h11⟩
        sym =>
          fsteps_nogrp
          tactic =>
            exact hQ md sb' m' rfl rfl rfl rfl rfl rfl rfl rfl hWf'
              (vsolv_ccd_join hm') (fun _ => hProg)
    · -- Branch 2: `prob->n_groups != 0ULL`
      ftactic =>
        have hNgNe : ps.nGroups ≠ 0#64 := by assumption
        have hPpos : P.ng > 0 := by
          cases h : P.ng with
          | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hNgNe
          | succ _ => exact Nat.succ_pos _
        have hPngNe : P.ng ≠ 0 := by omega
        have hEffEq : ps.nGroups.toNat = P.effNg := by
          unfold UnifiedProb.effNg; simp [beq_false_of_ne hPngNe, hPng]
        have hKindLen : pb.gKindWs.length = P.ng :=
          (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).2.1
        refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, ())) rfl
          (hRefr (probPtr, st.pBeta, st.pR, ()) mem _ X
            ⟨ps, pb, P, sb.betaWs, sb.rWs, _, vsolv_refr_split hm, hVal,
              hWf.1, hWf.2.2.2.2.2.2.1,
              fun rWs1 m1 hrL1 hm1 _ => ?_⟩)
        let sb1 : VsolvBufs := { sb with rWs := rWs1 }
        have hWf1 : VsolvBufsWf P.n P.p P.ng st sb1 := by
          rcases hWf with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩
          exact ⟨h1, h2, h3, h4, h5, h6, hrL1, h8, h9, h10, h11⟩
        have hm1Pack : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb1 ⋆ R) m1 :=
          vsolv_refr_join hm1
        have hm1Hdr := vsolv_view_hdrs hm1Pack
        clear hm hmHdr hm1
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJng : ∀ (ng : BitVec 64), ng.toNat = P.effNg → J (ng, ()) m1 := by
              intro ng hngEq
              apply hJ (ng, ()) m1
              refine wp_loop_inv (ts := [f64, i64])
                (fun (_, g, ()) ml => g.toNat ≤ P.effNg ∧
                  ∃ sbL : VsolvBufs,
                    BlockPreserved sb sbL ∧
                    VsolvBufsWf P.n P.p P.ng st sbL ∧
                    (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sbL ⋆ R) ml)
                (fun (_, g, ()) _ => P.effNg - g.toNat)
                (fun Jg hJg => ?_)
                (fun Jg (maxDiff, g, ()) ml hinvG ihG => ?_)
              · sym =>
                  fsteps_nogrp
                  tactic => exact ⟨Nat.zero_le _, sb1, blockPreserved_refl sb, hWf1, hm1Pack⟩
              · rcases hinvG with ⟨hgLe, sbL, hPres, hWfL, hml⟩
                sym =>
                  fsteps_nogrp
                  · -- Loop body (`g < ng`)
                    fstep
                    ftactic =>
                      have hgLt : g.toNat < P.effNg := by
                        dsimp only [UnifiedProb.effNg] at hngEq ⊢; omega
                      have hg1 := bv64_add1_toNat g (by unfold bwenMaxDim at hEffNgLe; omega)
                      have hJk : ∀ kd : BitVec 32, J (kd, ()) ml := by
                        intro kd
                        apply hJ (kd, ()) ml
                        sym =>
                          fstep
                          ftactic =>
                            have hJd : ∀ (d : BitVec 64) (sbL' : VsolvBufs) (ml' : Mem 64),
                                BlockPreserved sb sbL' →
                                VsolvBufsWf P.n P.p P.ng st sbL' →
                                (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sbL' ⋆ R) ml' →
                                J (d, ()) ml' := by
                              intro d sbL' ml' hPres' hWfL' hml'
                              apply hJ (d, ()) ml'
                              have hStepInv : (g + 1).toNat ≤ P.effNg ∧
                                  ∃ sbN, BlockPreserved sb sbN ∧
                                    VsolvBufsWf P.n P.p P.ng st sbN ∧
                                    (ProbMem probPtr ps pb ⋆
                                      VsolvStateMem stPtr st sbN ⋆ R) ml' :=
                                ⟨by rw [hg1]; exact hgLt, sbL', hPres', hWfL', hml'⟩
                              sym =>
                                fsteps
                                · tactic => rw [hg1]; omega
                                · tactic => exact hStepInv
                                · tactic => rw [hg1]; omega
                                · tactic => exact hStepInv
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · -- `kd == BWEN_KIND_GROUP_SGL`
                                ftactic =>
                                  refine head_wp_call (vs := (probPtr, stPtr, g, ())) rfl
                                    (hSgl (probPtr, stPtr, g, ()) ml _ X
                                      ⟨ps, pb, P, st, sbL, R, hml, hVal, hWfL, hgLt,
                                        fun d sbL' ml' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hml' => ?_⟩)
                                  have hPres' : BlockPreserved sb sbL' :=
                                    ⟨h1.trans hPres.1, h2.trans hPres.2.1,
                                     h3.trans hPres.2.2.1, h4.trans hPres.2.2.2.1,
                                     h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1,
                                     h7.trans hPres.2.2.2.2.2.2.1,
                                     h8.trans hPres.2.2.2.2.2.2.2⟩
                                  sym =>
                                    fsteps_nogrp
                                    tactic => exact hJd d sbL' ml' hPres' hWf' hml'
                              · -- `kd != BWEN_KIND_GROUP_SGL`
                                ftactic =>
                                  refine head_wp_call (vs := (probPtr, stPtr, g, ())) rfl
                                    (hElit (probPtr, stPtr, g, ()) ml _ X
                                      ⟨ps, pb, P, st, sbL, R, hml, hVal, hWfL, hgLt,
                                        fun d sbL' ml' h1 h2 h3 h4 h5 h6 h7 _ h8 hWf' hml' => ?_⟩)
                                  have hPres' : BlockPreserved sb sbL' :=
                                    ⟨h1.trans hPres.1, h2.trans hPres.2.1,
                                     h3.trans hPres.2.2.1, h4.trans hPres.2.2.2.1,
                                     h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1,
                                     h7.trans hPres.2.2.2.2.2.2.1,
                                     h8.trans hPres.2.2.2.2.2.2.2⟩
                                  sym =>
                                    fsteps_nogrp
                                    tactic => exact hJd d sbL' ml' hPres' hWf' hml'
                      clear hJ
                      have hmlKind := vsolv_view_grp_kind hml hNgNe
                      have hgLtK : g.toNat < pb.gKindWs.length := by
                        rw [hKindLen, ← hPng, hEffEq]; exact hgLt
                      sym =>
                        fsteps_nogrp
                  · -- Loop exit (`g = effNg`)
                    tactic =>
                      exact hQ maxDiff sbL ml hPres.1 hPres.2.1 hPres.2.2.1 hPres.2.2.2.1
                        hPres.2.2.2.2.1 hPres.2.2.2.2.2.1 hPres.2.2.2.2.2.2.1
                        hPres.2.2.2.2.2.2.2 hWfL hml (fun h0 => absurd h0 hPngNe)
            clear hJ
            sym =>
              fsteps_nogrp
              tactic => exact hEffEq

/-! ## 3. `bwen_vsolv_apply_screen_pins_wp` -/

set_option maxHeartbeats 600000 in
/-- `bwen_vsolv_apply_screen_pins` satisfies `bwenVsolvApplyScreenPinsSpec`, preserving
`changed = false → sb'.betaWs = sb.betaWs` across the `j < p` loop. -/
public theorem bwen_vsolv_apply_screen_pins_wp (Γ : Env)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec) :
    ∀ xs m Q X, bwenVsolvApplyScreenPinsSpec xs m Q X →
      Func.wp Γ bwen_vsolv_apply_screen_pins_body xs m Q X := by
  rintro ⟨probPtr, stPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hQ⟩
  unfold Func.wp bwen_vsolv_apply_screen_pins_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hPnMax; omega
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hScrL : sb.scrBs.length = P.p := hWf.2.2.1
  have hmHdr := vsolv_view_hdrs hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [.bool, i64])
        (fun (anyCh, j, ()) ml => j.toNat ≤ P.p ∧
          ∃ betaWsL rWsL : List (BitVec 64),
            betaWsL.length = P.p ∧ rWsL.length = P.n ∧
            (anyCh = false → betaWsL = sb.betaWs) ∧
            (ProbMem probPtr ps pb ⋆
              VsolvStateMem stPtr st { sb with betaWs := betaWsL, rWs := rWsL } ⋆ R) ml)
        (fun (_, j, ()) _ => P.p - j.toNat)
        (fun Jj hJj => ?_)
        (fun Jj (anyCh, j, ()) ml hinvJ ihJ => ?_)
      · sym =>
          fsteps_nogrp
          tactic => exact ⟨Nat.zero_le _, sb.betaWs, sb.rWs, hWf.1, hWf.2.2.2.2.2.2.1,
            fun _ => rfl, hm⟩
      · rcases hinvJ with ⟨hjLe, betaWsL, rWsL, hbL, hrL, hChEq, hml⟩
        have hmlView := pins_view_open hml
        clear hml
        sym =>
          fsteps_nogrp
          · -- Loop body (`j < p`)
            fstep
            ftactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
              have hJany : ∀ (anyCh' : Bool) (betaWsL' rWsL' : List (BitVec 64)) (ml' : Mem 64),
                  betaWsL'.length = P.p → rWsL'.length = P.n →
                  (anyCh' = false → betaWsL' = sb.betaWs) →
                  (ProbMem probPtr ps pb ⋆
                    VsolvStateMem stPtr st { sb with betaWs := betaWsL', rWs := rWsL' } ⋆ R) ml' →
                  J (anyCh', ()) ml' := by
                intro anyCh' betaWsL' rWsL' ml' hbL' hrL' hChEq' hml'
                apply hJ (anyCh', ()) ml'
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hj1]; omega
                  · tactic => exact ⟨by rw [hj1]; omega, betaWsL', rWsL', hbL', hrL', hChEq', hml'⟩
              clear hJ
              sym =>
                fsteps_nogrp
                · -- `sc != BWEN_SCREEN_ACTIVE`
                  fstep
                  ftactic =>
                    have hJtgt : ∀ (target : BitVec 64), J (target, ()) ml := by
                      intro target
                      apply hJ (target, ()) ml
                      sym =>
                        fsteps
                        · -- `diff != 0.0` -> store `st->beta[j] = target`, call `bwen_vsolv_axpy`
                          ftactic =>
                            let colWs := (pb.xWs.drop (j.toNat * P.n)).take P.n
                            have hcolL : colWs.length = ps.n.toNat := by
                              have hfit := col_fit hVal hjLt
                              dsimp only [colWs]; rw [List.length_take, List.length_drop]; omega
                            refine head_wp_call
                              (vs := (st.pR, ps.pX + j * ps.n * 8#64, r ^^^ ivSignMask, ps.n, ()))
                              rfl
                              (hAxpy (st.pR, ps.pX + j * ps.n * 8#64, r ^^^ ivSignMask, ps.n, ())
                                _ _ X
                                ⟨rWsL, colWs, _, pins_axpy_from_view hVal hjLt (by assumption),
                                  by omega, hcolL, hn58,
                                  fun rWsL' m' hrL' hm' _ => ?_⟩)
                            sym =>
                              fsteps
                              tactic =>
                                exact hJany true _ rWsL' m' (Eq.trans (by assumption) hbL)
                                  (by omega) (fun h => nomatch h) (pins_axpy_close hVal hjLt hm')
                        · -- `diff == 0.0`
                          tactic =>
                            exact hJany anyCh betaWsL rWsL ml hbL hrL hChEq
                              (pins_view_close hmlView)
                    clear hJ
                    sym =>
                      fsteps
                · -- `sc == BWEN_SCREEN_ACTIVE`
                  tactic =>
                    exact hJany anyCh betaWsL rWsL ml hbL hrL hChEq (pins_view_close hmlView)
          · -- Loop exit (`j = p`)
            tactic =>
              let sb' : VsolvBufs := { sb with betaWs := betaWsL, rWs := rWsL }
              have hWf' : VsolvBufsWf P.n P.p P.ng st sb' := by
                rcases hWf with ⟨_, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩
                exact ⟨hbL, h2, h3, h4, h5, h6, hrL, h8, h9, h10, h11⟩
              exact hQ anyCh sb' ml rfl rfl rfl rfl rfl rfl rfl rfl rfl hChEq hWf'
                (pins_view_close hmlView)

#assert_std3 bwen_vsolv_monotone_block_cycle_wp
#assert_std3 bwen_vsolv_apply_screen_pins_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlockCycleAndPins
