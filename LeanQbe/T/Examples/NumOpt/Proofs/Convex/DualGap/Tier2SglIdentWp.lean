/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2ElitIdentWp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2IdentMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglBisectMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglAssemble
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2BlockRate
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2SglIdentWp`: Inactive `GROUP_SGL` & Full-Cycle Identification WP

Verifies (`<= std3`, zero `maxHeartbeats` overrides):
1. `bwen_vsolv_update_group_sgl_zero_wp` (`bwenVsolvUpdateGroupSglZeroSpec`): when `T2.sStar gF =
0`,
   both singleton (`g1 - g0 = 1`) and multi-coordinate (`g1 - g0 ≥ 2`) `GROUP_SGL` updates set every
   coordinate in `[g0, g1)` to exact `0.0` (with zero bisection!) and achieve exact monotone descent
   `P.unifiedObj β' s' ≤ P.unifiedObj β0 sInit`.
2. `bwen_vsolv_monotone_block_cycle_t2_ident_wp` (`bwenVsolvMonotoneBlockCycleT2IdentSpec`):
   composes `bwen_vsolv_refresh_residual` + per-block updates across all `g < P.effNg` to deliver
   `Tier2InactiveIdentified P T2.βstar T2.sStar β'` and `P.unifiedObj β' s' - P.unifiedObj β* s* ≤
   ε0 + T2.E_final_cyc`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2SglIdentWp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglAssemble
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate hiding
  wp_join_same_eb wp_join0_same_eb not_iv_is_nan_of_fin
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2IdentMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2ElitIdentWp
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. C0 Subexpressions & Pure Helper Lemmas -/

private c0_subexpr! sglZMainSub from bwen_vsolv_update_group_sgl_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! sglZSingSub from bwen_vsolv_update_group_sgl_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzT]

private c0_subexpr! sglZLoop2Sub from sglZMainSub at
  [to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! sglZMainExitEntrySub from sglZMainSub at
  [to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, entry]

private c0_subexpr! sglZLoop1PostGjSub from sglZMainSub at
  [to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! sglZSingProxSub from bwen_vsolv_update_group_sgl_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzT,
   to_call "bwen_vsolv_dot", callSkip 1, to_group, entry]

public section

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-- Heap bundle for `bwen_vsolv_update_group_sgl` (mutating `betaWs`, `rWs`, `betaTmpWs`). -/
private def SglZMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (betaWs rWs btWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆
    VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs := rWs, betaTmpWs := btWs } ⋆ R

private theorem sglZ_view_hdr {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {b r bt : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : SglZMem probPtr stPtr ps pb st sb b r bt R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
        array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆
        VsolvStateMem stPtr st { sb with betaWs := b, rWs := r, betaTmpWs := bt } ⋆ R)) m := by
  unfold SglZMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold Shield; exact sep_cast hm (by sep_perm)

private theorem sglZ_view_grad {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {b r bt : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (g0 : BitVec 64)
    (hm : SglZMem probPtr stPtr ps pb st sb b r bt R m)
    (hbtL : bt.length = ps.p.toNat) (hg0Le : g0.toNat ≤ ps.p.toNat) (hpM : ps.p.toNat ≤
      bwenMaxDim) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 (stPtr + 72#64) [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      array64 st.pBeta b ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
      array64 (st.pBetaTmp + g0 * 8#64) (bt.drop g0.toNat) ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        BwenCertOutMem stPtr st.cert ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pR r ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp (bt.take g0.toNat) ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hAddr : st.pBetaTmp + BitVec.ofNat 64 (8 * g0.toNat) = st.pBetaTmp + g0 * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq;
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : 8 * g0.toNat < 2 ^ 64), Nat.mul_comm]
  unfold SglZMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem at hm
  rw [bwenVsolvStateMem_split_cert, array64_split_at st.pBetaTmp bt g0.toNat (by omega),
    hAddr] at hm
  unfold Shield; exact sep_cast hm (by sep_perm)

private theorem sglZ_of_grad {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {b r btPre btPost : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (g0 : BitVec 64)
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 (stPtr + 72#64) [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      array64 st.pBeta b ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
      array64 (st.pBetaTmp + g0 * 8#64) btPost ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        BwenCertOutMem stPtr st.cert ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pR r ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp btPre ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m)
    (hpreL : btPre.length = g0.toNat) (hg0Le : g0.toNat ≤ ps.p.toNat) (hpM : ps.p.toNat ≤
      bwenMaxDim) :
    SglZMem probPtr stPtr ps pb st sb b r (btPre ++ btPost) R m := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hAddr : st.pBetaTmp + BitVec.ofNat 64 (8 * btPre.length) = st.pBetaTmp + g0 * 8#64 := by
    rw [hpreL]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : 8 * g0.toNat < 2 ^ 64), Nat.mul_comm]
  unfold Shield at hm; unfold SglZMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem
  rw [bwenVsolvStateMem_split_cert, array64_append, hAddr]; exact sep_cast hm (by sep_perm)

private theorem col_addr_eq_sz {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjnLt : j.toNat * P.n < 2 ^ 41 := by
    have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]

private theorem col_fit_sz {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega

private theorem colSlice_getD_sz {xWs : List (BitVec 64)} {off n : Nat}
    (hb : off + n ≤ xWs.length) (i : Fin n) :
    ((xWs.drop off).take n).getD i.val 0#64 = xWs.getD (off + i.val) 0#64 := by
  rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
    getElem_eq_getD xWs 0#64 (by omega) rfl]

private theorem dot_sglZ_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {b r bt : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [f64] → Expr Val Cont [f64]}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    {args : Tup (Arg Val) [i64, i64, i64]} (hargs : vals args = (ps.pX + j * ps.n * 8#64, st.pR,
      ps.n, ()))
    (hm : SglZMem probPtr stPtr ps pb st sb b r bt R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : r.length = P.n)
    (hk : ∀ (dotVal : BitVec 64),
      ((∀ i : Fin P.n, f64IsFinite (r.getD i.val 0#64) = true) →
       2 * finSum (fun i : Fin P.n => (P.X i ⟨j.toNat, hj⟩ * f64ValRat (r.getD i.val 0#64)).abs) +
         2 * (P.n : Rat) * eta64 < pow2Z 900 →
       f64IsFinite dotVal = true ∧
       (f64ValRat dotVal - dot (P.col ⟨j.toNat, hj⟩) (fun i => f64ValRat (r.getD i.val 0#64))).abs ≤
         2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
           (P.X i ⟨j.toNat, hj⟩ * f64ValRat (r.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64) →
      wp Γ Q X (k (dotVal, ())) m) :
    wp Γ Q X (Expr.call "bwen_vsolv_dot" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit_sz hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, r,
    SglZMem probPtr stPtr ps pb st sb b r bt R, hm, ?_, ?_, ?_, ?_, fun v hAcc _ => ?_⟩
  · intro mR hmR
    refine ⟨?_, ?_⟩
    · rw [col_addr_eq_sz hVal hj]; unfold SglZMem ProbMem at hmR
      rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hmR
      exact ⟨_, sep_cast hmR (by sep_perm)⟩
    · unfold SglZMem VsolvStateMem at hmR
      exact ⟨_, sep_cast hmR (by sep_perm)⟩
  · simp [List.length_take, List.length_drop, hPn]; omega
  · omega
  · unfold bwenMaxDim at hnM; omega
  · refine hk v fun hrFin h900 => ?_
    have hXfin : ∀ i : Fin ps.n.toNat,
        f64IsFinite (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) = true ∧
        f64IsFinite (r.getD i.val 0#64) = true := fun i => by
      have hiP : i.val < P.n := hPn ▸ i.isLt
      rw [colSlice_getD_sz hfit ⟨i.val, hiP⟩]
      exact ⟨(hX ⟨i.val, hiP⟩ ⟨j.toNat, hj⟩).1, hrFin ⟨i.val, hiP⟩⟩
    have hEqAbs : finSum (fun i : Fin ps.n.toNat =>
          (f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) *
            f64ValRat (r.getD i.val 0#64)).abs) =
        finSum (fun i : Fin P.n => (P.X i ⟨j.toNat, hj⟩ * f64ValRat (r.getD i.val 0#64)).abs) := by
      have aux : ∀ (m : Nat) (hm : m = P.n) (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only;
          rw [colSlice_getD_sz hfit ⟨i.val, hPn ▸ i.isLt⟩,
          (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hEqDot : dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64))
          (fun i => f64ValRat (r.getD i.val 0#64)) =
        dot (P.col ⟨j.toNat, hj⟩) (fun i => f64ValRat (r.getD i.val 0#64)) := by
      unfold dot UnifiedProb.col
      have aux : ∀ (m : Nat) (hm : m = P.n) (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only;
          rw [colSlice_getD_sz hfit ⟨i.val, hPn ▸ i.isLt⟩,
          (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hres := hAcc (hPn.symm ▸ hnM) hXfin (by rw [hEqAbs, hPn]; exact h900)
    rw [hEqDot, hEqAbs, hPn] at hres; exact ⟨hres.1, hres.2.1⟩

private theorem axpy_sglZ_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr j negDiff : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {b r bt : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont [f64]}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {args : Tup (Arg Val) [i64, i64, f64, i64]} (hargs : vals args = (st.pR,
      ps.pX + j * ps.n * 8#64, negDiff, ps.n, ()))
    (hm : SglZMem probPtr stPtr ps pb st sb b r bt R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : r.length = P.n)
    (hk : ∀ (r' : List (BitVec 64)) (m' : Mem 64),
      r'.length = P.n → SglZMem probPtr stPtr ps pb st sb b r' bt R m' →
      (∀ i : Fin P.n, f64IsFinite negDiff = true → f64IsFinite (r.getD i.val 0#64) = true →
        r'.getD i.val 0#64 =
          f64Fma negDiff (pb.xWs.getD (j.toNat * P.n + i.val) 0#64) (r.getD i.val 0#64)) →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call "bwen_vsolv_axpy" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit_sz hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Rrest : Mem 64 → Prop :=
    BwenProbMem probPtr ps ⋆ array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n))) (pb.xWs.drop (j.toNat * P.n +
      P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    BwenVsolvStateMem stPtr st ⋆ array64 st.pBeta b ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp bt ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R
  have hmAx : (array64 st.pR r ⋆
    array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Rrest) m := by
    rw [col_addr_eq_sz hVal hj]; unfold SglZMem ProbMem VsolvStateMem at hm
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
    dsimp only [Rrest]; exact sep_cast hm (by sep_perm)
  refine head_wp_call hargs ?_
  refine hAxpy _ m _ X ⟨r, (pb.xWs.drop (j.toNat * P.n)).take P.n, Rrest, hmAx,
    by omega, by simp [List.length_take, List.length_drop, hPn]; omega,
    by unfold bwenMaxDim at hnM; omega, fun r' m' hrL' hm' hFma => ?_⟩
  have hmRe : SglZMem probPtr stPtr ps pb st sb b r' bt R m' := by
    rw [col_addr_eq_sz hVal hj] at hm'; unfold SglZMem ProbMem VsolvStateMem
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit]
    dsimp only [Rrest] at hm'; exact sep_cast hm' (by sep_perm)
  refine hk r' m' (by omega) hmRe fun i hscF hrF => ?_
  have h1 := hFma ⟨i.val, hPn.symm ▸ i.isLt⟩ hscF (by
    rw [colSlice_getD_sz hfit i];
    exact (hX i ⟨j.toNat, hj⟩).1) hrF
  rwa [colSlice_getD_sz hfit i] at h1

private theorem sglZ_ratPow_le_16pu {p k : Nat} (hk : k ≤ p + 1) (hp : p ≤ bwenMaxDim) :
    ratPow (1 + u64) k ≤ 1 + 16 * ((p : Rat) + 1) * u64 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hp20 : (p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z hp
  have hp1 : (p : Rat) + 1 ≤ pow2Z 21 := by
    have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have := pow2Z_add_one 20; grind
  have hpu : 16 * ((p : Rat) + 1) * u64 ≤ 1 := by
    have h16 : 16 * ((p : Rat) + 1) ≤ pow2Z 25 := by
      have := Rat.mul_le_mul_of_nonneg_left hp1 (by decide : (0 : Rat) ≤ 16)
      have h25 : (16 : Rat) * pow2Z 21 = pow2Z 25 := by
        rw [show (25 : Int) = ((4 : Nat) : Int) + 21 by omega, pow2Z_add, pow2Z_nat_eq 4]; rfl
      grind only
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := p);
      grind) (Rat.le_of_lt u64_pos) h16 u64_le_pow2Z_z (by omega : (25 : Int) + (-53) ≤ 0)
    rwa [pow2Z_zero] at hm
  have aux : ∀ m, m ≤ p + 1 → ratPow (1 + u64) m ≤ 1 + 2 * (m : Rat) * u64 := by
    intro m hm; induction m with
    | zero => unfold ratPow; grind
    | succ m ih =>
      have hprev := ih (by omega)
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := Rat.natCast_add _ _
      have hmLe : (m : Rat) ≤ (p : Rat) + 1 := by
        have h1 := Rat.natCast_le_natCast.mpr (show m ≤ p + 1 by omega)
        rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h1
      have h2mu : 2 * (m : Rat) * u64 ≤ 1 := by
        have := Rat.mul_le_mul_of_nonneg_right hmLe (Rat.le_of_lt u64_pos)
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt u64_pos); grind
      have hm1 := Rat.mul_le_mul_of_nonneg_left hprev (by have := u64_pos; grind : 0 ≤ 1 + u64)
      have hm2 := Rat.mul_le_mul_of_nonneg_right h2mu (Rat.le_of_lt u64_pos)
      unfold ratPow; rw [hcast]; grind
  have h1 := aux k hk
  have hkLe : (k : Rat) ≤ (p : Rat) + 1 := by
    have := Rat.natCast_le_natCast.mpr hk; rw [Rat.natCast_add] at this; exact this
  have h2 := Rat.mul_le_mul_of_nonneg_right hkLe (Rat.le_of_lt u64_pos)
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos); have := u64_pos;
    grind

private theorem sglZ_sing_prox_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {aJ cJ lpJ lnJ loJ hiJ : BitVec 64} {Jprox : Cont [f64]} {m1 : Mem 64}
    (hGood : ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ)
    (hJprox : Jprox (vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ, ()) m1) :
    wp Γ Q X (sglZSingProxSub aJ cJ lpJ lnJ loJ hiJ (Jprox, ())) m1 := by
  unfold sglZSingProxSub
  rcases hGood with ⟨hcF, haF, haPos, hlpF, hlnF, hloD, hhiD, hBrP, hBrN⟩
  have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := (fcmpLeaf_gt_zero_iff haF).mpr haPos
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_same_eb (ts := [f64])
          (fun (xUnc, ()) => f64IsFinite xUnc = true ∧
            xUnc = (if fcmpLeaf .gt .d cJ lpJ then f64Div (f64Sub cJ lpJ) aJ
                    else if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then f64Div (f64Add cJ lnJ) aJ
                    else 0#64))
          (fun Jx hJx => ?_) (fun _ (xUnc, ()) ⟨hxF, hxEq⟩ => ?_)
        · sym =>
            fsteps_nogrp
            · tactic =>
                rename_i numSub hnumSub hqPos; revert r hqPos; intro qPos hqPos
                have hgt : fcmpLeaf .gt .d cJ lpJ = true := by assumption
                have ⟨hsubNN, _, hdivNN, hqF⟩ := hBrP ((fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt)
                have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumSub hsubNN;
                  rw [hnumEq] at hqPos
                have hqEq := floatResultRel_eq_pack_of_res_not_nan hqPos hdivNN
                rw [hqEq]; exact ⟨hqF, by simp only [hgt, ↓reduceIte]⟩
            · ftactic =>
                have hgtF : fcmpLeaf .gt .d cJ lpJ = false := by assumption
                refine wp_join_same_eb (ts := [f64])
                  (fun (xUnc2, ()) => f64IsFinite xUnc2 = true ∧
                    xUnc2 =
                      (if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then f64Div (f64Add cJ lnJ)
                      aJ else 0#64))
                  (fun Jx2 hJx2 => ?_) (fun _ (xUnc2, ()) ⟨hxF2, hxEq2⟩ => ?_)
                · sym =>
                    fsteps_nogrp
                    · tactic =>
                        rename_i numAdd hnumAdd hqNeg; revert r hqNeg; intro qNeg hqNeg
                        have hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true := by assumption
                        have hltR : f64ValRat cJ < -f64ValRat lnJ := by
                          rw [← f64ValRat_neg];
                            exact (fcmpLeaf_eq_rat_lt hcF (by rwa [f64IsFinite_fneg])).mp hlt
                        have ⟨haddNN, _, hdivNN, hqF⟩ := hBrN hltR
                        have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumAdd haddNN;
                          rw [hnumEq] at hqNeg
                        have hqEq := floatResultRel_eq_pack_of_res_not_nan hqNeg hdivNN
                        rw [hqEq]; exact ⟨hqF, by simp only [hlt, ↓reduceIte]⟩
                    · tactic =>
                        have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := by assumption
                        simp only [hltF, Bool.false_eq_true, ↓reduceIte];
                          exact ⟨f64IsFinite_zero, rfl⟩
                · peel_blocks; sym =>
                    fsteps_nogrp;
                    tactic => simp only [hgtF, Bool.false_eq_true, ↓reduceIte]; exact ⟨hxF2, hxEq2⟩
        · peel_blocks
          refine wp_join_same_eb (ts := [f64])
            (fun (cl, ()) => cl = (if fcmpLeaf .lt .d xUnc loJ then loJ
              else if fcmpLeaf .gt .d xUnc hiJ then hiJ else xUnc))
            (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
          · refine wp_join0_same_eb False (fun Jnan hJnan => ?_) (fun _ hF => False.elim hF)
            sym =>
              fsteps_nogrp
              · tactic => exact not_iv_is_nan_of_fin hxF (by assumption)
              · tactic =>
                  have hlt : fcmpLeaf .lt .d xUnc loJ = true := (by assumption);
                  simp only [hlt, ↓reduceIte]
              · tactic =>
                  have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                  have hgt : fcmpLeaf .gt .d xUnc hiJ = true := by assumption
                  simp only [hltF, hgt, Bool.false_eq_true, ↓reduceIte]
              · tactic =>
                  have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                  have hgtF : fcmpLeaf .gt .d xUnc hiJ = false := by assumption
                  simp only [hltF, hgtF, Bool.false_eq_true, ↓reduceIte]
          · peel_blocks; sym =>
              fsteps_nogrp
              tactic =>
                have hv : vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ = cl := by
                  unfold vsolvScalarProxStep;
                    simp only [haGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hxEq, hcl]
                rw [← hv]; exact hJprox

/-! ## 2. Inactive Multi-Coord `GROUP_SGL` Loop 2 & Main WP (`t_star = 0`, `β'_g = 0`) -/

private theorem sglZ_loop2_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g0 g1 gw lg : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) {st : BwenVsolvStateStruct} {sb : VsolvBufs} {btL : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64} {sInit : Fin P.effNg → Rat}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hVal : ValidatedProb ps pb P) (hbL : sb.betaWs.length = P.p) (hrL : sb.rWs.length = P.n)
    (hbtL : btL.length = P.p) (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hLgGe : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ f64ValRat lg)
    (hSoftLe : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j)
      (f64ValRat lg * f64ValRat (sb.betaWs.getD j.val 0#64) +
        P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) j))) ≤ ratSq (P.gWeight gF))
    (hZeroBox : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.loVal k ≤ 0 ∧ 0 ≤ T2.hiVal k)
    (hβ0Fin : ∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true)
    (hBox0 : P.BoxFeas (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)))
    (hs0NB : P.NormBounds (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) sInit)
    (hr0Fin : ∀ i : Fin P.n, f64IsFinite (sb.rWs.getD i.val 0#64) = true)
    (hr0Drift : ∀ i : Fin P.n,
      (f64ValRat (sb.rWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound T2.R (P.g0 gF))
    (hm0 : SglZMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R mem)
    (hQ : BoxP (∀ (md : BitVec 64) (b' r' bt' : List (BitVec 64)) (ml : Mem 64),
      b'.length = P.p → r'.length = P.n → bt'.length = P.p →
      SglZMem probPtr stPtr ps pb st sb b' r' bt' R ml →
      let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
      let β' : RVec P.p := fun c => f64ValRat (b'.getD c.val 0#64)
      (∀ c : Fin P.p,
        ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) → b'.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) →
      (∀ c : Fin P.p, f64IsFinite (b'.getD c.val 0#64) = true) → P.BoxFeas β' →
      (∀ i : Fin P.n, f64IsFinite (r'.getD i.val 0#64) = true) →
      (∀ i : Fin P.n,
        (f64ValRat (r'.getD i.val 0#64) - P.res β' i).abs ≤ tier2DriftBound T2.R (P.g1 gF)) →
      (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = 0) →
      (∃ s' : Fin P.effNg → Rat, P.NormBounds β' s' ∧ (∀ g', g' ≠ gF → s' g' = sInit g') ∧
        P.unifiedObj β' s' ≤ P.unifiedObj β0 sInit) →
      Q (md, ()) ml)) :
    wp Γ Q X (sglZLoop2Sub probPtr stPtr ps.n g0 g1 gw lg (st.pBetaTmp +
      g0 * 8#64) false 0#64 0#64) mem := by
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPp := hVal.2.1; have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF;
    have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg0Le : g0.toNat ≤ ps.p.toNat := by omega
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
    have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hColX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0gt0 : fcmpLeaf .gt .d 0#64 0#64 = false := by decide
  unfold sglZLoop2Sub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, f64])
        (fun (j2, _, ()) ml => g0.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1.toNat ∧
          ∃ b2 r2 : List (BitVec 64), b2.length = P.p ∧ r2.length = P.n ∧
            SglZMem probPtr stPtr ps pb st sb b2 r2 btL R ml ∧
            let β2 : RVec P.p := fun c => f64ValRat (b2.getD c.val 0#64)
            (∀ c : Fin P.p,
              ¬(P.g0 gF ≤ c.val ∧ c.val < j2.toNat) →
              b2.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
            (∀ c : Fin P.p, f64IsFinite (b2.getD c.val 0#64) = true) ∧ P.BoxFeas β2 ∧
            (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < j2.toNat → β2 c = 0) ∧
            (∀ i : Fin P.n, f64IsFinite (r2.getD i.val 0#64) = true) ∧
            (∀ i : Fin P.n,
              (f64ValRat (r2.getD i.val 0#64) - P.res β2 i).abs ≤ tier2DriftBound T2.R j2.toNat))
        (fun (j2, _, ()) _ => g1.toNat - j2.toNat)
        (fun J2 hJ2 => by
          sym =>
            fsteps; tactic =>
            exact ⟨Nat.le_refl _, by omega, sb.betaWs, sb.rWs, hbL, hrL, hm0,
              fun _ _ => rfl, hβ0Fin, hBox0, fun _ h1 h2 =>
                by omega, hr0Fin, hg0Eq.symm ▸ hr0Drift⟩)
        (fun J2 (j2, md2, ()) ml hinv2 ih2 => ?_)
      rcases hinv2 with ⟨hg0j2, hj2g1, b2, r2, hb2L, hr2L, hm2, hLoc2, hβ2Fin, hBox2, hZero2,
        hr2Fin, hr2Drift⟩
      let β2 : RVec P.p := fun c => f64ValRat (b2.getD c.val 0#64)
      have hG2 := sglZ_view_grad g0 hm2 (by omega) hg0Le (by omega); clear hm0
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj2Lt : j2.toNat < g1.toNat := by assumption
            have hj2p : j2.toNat < P.p := by omega
            let jF : Fin P.p := ⟨j2.toNat, hj2p⟩
            have hCj := hCoord jF
            have hloG : pb.loWs[j2.toNat]'(by omega) = pb.loWs.getD jF.val 0#64 :=
              getElem_eq_getD pb.loWs 0#64 (i := j2.toNat) (j := j2.toNat) (by omega) rfl
            have hhiG : pb.hiWs[j2.toNat]'(by omega) = pb.hiWs.getD jF.val 0#64 :=
              getElem_eq_getD pb.hiWs 0#64 (i := j2.toNat) (j := j2.toNat) (by omega) rfl
            have holdG : b2[j2.toNat]'(by omega) = b2.getD jF.val 0#64 :=
              getElem_eq_getD b2 0#64 (i := j2.toNat) (j := j2.toNat) (by omega) rfl
            have hloFin : f64IsFinite (pb.loWs.getD jF.val 0#64) = true ∧
              f64ValRat (pb.loWs.getD jF.val 0#64) = T2.loVal jF := by
              have hD := hCj.2.2.2.2.2.2.1; rw [T2.hlo jF] at hD; unfold decodeLoBound at hD
              by_cases hf : f64IsFinite (pb.loWs.getD jF.val 0#64) = true
              · simp only [hf, ↓reduceIte, Option.some.injEq] at hD; exact ⟨hf, hD⟩
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hD; split at hD <;> cases hD
            have hhiFin : f64IsFinite (pb.hiWs.getD jF.val 0#64) = true ∧
              f64ValRat (pb.hiWs.getD jF.val 0#64) = T2.hiVal jF := by
              have hD := hCj.2.2.2.2.2.2.2; rw [T2.hhi jF] at hD; unfold decodeHiBound at hD
              by_cases hf : f64IsFinite (pb.hiWs.getD jF.val 0#64) = true
              · simp only [hf, ↓reduceIte, Option.some.injEq] at hD; exact ⟨hf, hD⟩
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hD; split at hD <;> cases hD
            have hzb := hZeroBox jF (by dsimp only [jF]; omega) (by dsimp only [jF]; omega)
            have hloNG : fcmpLeaf .lt .d 0#64 (pb.loWs[j2.toNat]'(by omega)) = false := by
              rw [hloG]; by_cases ht : fcmpLeaf .lt .d 0#64 (pb.loWs.getD jF.val 0#64) = true
              · exfalso; have h1 := (fcmpLeaf_eq_rat_lt f64IsFinite_zero hloFin.1).mp ht;
                  rw [f64ValRat_zero, hloFin.2] at h1; grind
              · cases h : fcmpLeaf .lt .d 0#64 (pb.loWs.getD jF.val 0#64); rfl; exact absurd h ht
            have hhiNG : fcmpLeaf .gt .d 0#64 (pb.hiWs[j2.toNat]'(by omega)) = false := by
              rw [hhiG]; by_cases ht : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD jF.val 0#64) = true
              · exfalso; have h1 := (fcmpLeaf_eq_rat_gt f64IsFinite_zero hhiFin.1).mp ht;
                  rw [f64ValRat_zero, hhiFin.2] at h1; grind
              · cases h : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD jF.val 0#64); rfl; exact absurd h ht
            have hloN' :
                ¬((9218868437227405312#64 : BitVec 64).toNat <
                  (pb.loWs[j2.toNat]'(by omega) &&& 9223372036854775807#64).toNat) :=
              hloG ▸ decodeLoBound_not_nan hCj.2.2.2.2.2.2.1
            have hhiN' :
                ¬((9218868437227405312#64 : BitVec 64).toNat <
                  (pb.hiWs[j2.toNat]'(by omega) &&& 9223372036854775807#64).toNat) :=
              hhiG ▸ decodeHiBound_not_nan hCj.2.2.2.2.2.2.2
            refine wp_join_same_eb (ts := [f64]) (fun (nb, ()) => nb = 0#64)
              (fun Jnb hJnb => by
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_same_eb (ts := [f64]) (fun (nb2, ()) => nb2 = 0#64)
                      (fun Jnb2 hJnb2 => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_same_eb (ts := [f64]) (fun (cl, ()) => cl = 0#64)
                              (fun Jcl hJcl => by
                                refine wp_join0_same_eb False
                                  (fun _ _ => by sym => fsteps_nogrp; tactic => rfl)
                                  (fun _ hF => False.elim hF))
                              (fun _ (cl, ()) hcl => by
                                peel_blocks; sym =>
                                fsteps_nogrp;
                                tactic => exact hcl))
                      (fun _ (nb2, ()) hnb2 => by
                        peel_blocks; sym =>
                        fsteps_nogrp;
                        tactic => exact hnb2))
              (fun _ (nb, ()) hnbEq => ?_)
            peel_blocks; subst hnbEq
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i hdiffRel; revert r hdiffRel; intro diff hdiffRel; rw [holdG] at hdiffRel
                have hβ2Bd : ∀ c : Fin P.p, (β2 c).abs ≤ T2.R.M_β := fun c => by
                  have ⟨hloC, hhiC⟩ := hBox2 c; rw [T2.hlo c] at hloC; rw [T2.hhi c] at hhiC
                  unfold loSat at hloC; unfold hiSat at hhiC
                  have ⟨hbLo, hbHi⟩ := T2.hboxBd c
                  rw [rat_abs_le_iff] at hbLo hbHi ⊢; exact ⟨by grind, by grind⟩
                have hAxpyStep :=
                  tier2_axpy_drift_step T2.R jF hβ2Bd (hβ2Fin jF) rfl f64IsFinite_zero
                  (by
                    rw [f64ValRat_zero, show (0 : Rat).abs = 0 by decide];
                    exact T2.R.hMβ) hr2Fin hr2Drift (fun i => hColX i jF)
                have hdiffEq : diff = f64Sub 0#64 (b2.getD jF.val 0#64) :=
                  floatResultRel_eq_pack_of_res_not_nan hdiffRel hAxpyStep.1
                have hdiffF : f64IsFinite diff = true := hdiffEq.symm ▸ hAxpyStep.2.1
                have hBoxNext : P.BoxFeas (setCoord β2 jF 0) := fun c => by
                  unfold setCoord; by_cases hc : c = jF
                  · subst hc; simp only [↓reduceIte]; rw [T2.hlo jF, T2.hhi jF]; exact hzb
                  · simp only [hc, ↓reduceIte]; exact hBox2 c
                refine wp_join_group (ts := [f64])
                  (fun _ ml3 => ∃ b3 r3 : List (BitVec 64), b3.length = P.p ∧ r3.length = P.n ∧
                    SglZMem probPtr stPtr ps pb st sb b3 r3 btL R ml3 ∧
                    let β3 : RVec P.p := fun c => f64ValRat (b3.getD c.val 0#64)
                    (∀ c : Fin P.p,
                      ¬(P.g0 gF ≤ c.val ∧ c.val < j2.toNat + 1) →
                      b3.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
                    (∀ c : Fin P.p, f64IsFinite (b3.getD c.val 0#64) = true) ∧ P.BoxFeas β3 ∧
                    (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < j2.toNat + 1 → β3 c = 0) ∧
                    (∀ i : Fin P.n, f64IsFinite (r3.getD i.val 0#64) = true) ∧
                    (∀ i : Fin P.n,
                      (f64ValRat (r3.getD i.val 0#64) - P.res β3 i).abs ≤
                      tier2DriftBound T2.R (j2.toNat + 1)))
                  (fun _ _ ml3 ⟨b3, r3, hb3, hr3, hm3, hL3, hF3, hB3, hZ3, hrF3, hrD3⟩ => by
                    sym =>
                      fsteps
                      · tactic =>
                          have hj1 : (j2 + 1).toNat = j2.toNat + 1 := bv64_add1_toNat j2 (by omega);
                          rw [hj1]; omega
                      · tactic =>
                          have hj1 : (j2 + 1).toNat = j2.toNat + 1 := bv64_add1_toNat j2 (by omega)
                          rw [hj1];
                            exact ⟨by omega, by omega, b3, r3, hb3, hr3, hm3, hL3, hF3, hB3, hZ3,
                            hrF3, hrD3⟩)
                  (fun J3 hJ3 => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hdT : fcmpLeaf .ne .d diff 0#64 = true := by assumption
                      have hdiffNZ : f64ValRat diff ≠ 0 := fun h0 => by
                        have hc := (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mp hdT;
                          rw [f64ValRat_zero] at hc; exact hc h0
                      rename_i pk hpk hpkLen hm3
                      have hpkEq : pk = b2.set jF.val 0#64 := hpk
                      have hpreL : (btL.take g0.toNat).length = g0.toNat :=
                        List.length_take_of_le (by omega)
                      have hm3S : SglZMem probPtr stPtr ps pb st sb pk r2
                        (btL.take g0.toNat ++ btL.drop g0.toNat) R _ :=
                        sglZ_of_grad g0 (sep_cast hm3 (by sep_perm)) hpreL hg0Le (by omega)
                      rw [List.take_append_drop] at hm3S
                      refine axpy_sglZ_wp hAxpy rfl hm3S hVal hj2p hr2L fun r3 m3 hr3L hm3' hFma =>
                        ?_
                      sym =>
                        fsteps_nogrp
                        fjoin_same
                        · fsteps
                          tactic =>
                            have hβ3Eq : (fun c : Fin P.p =>
                              f64ValRat (pk.getD c.val 0#64)) = setCoord β2 jF 0 := by
                              funext c; rw [hpkEq]; unfold setCoord; by_cases hc : c = jF
                              · subst hc; simp only [↓reduceIte];
                                  rw [getD_set_self b2 jF.val 0#64 0#64 (by omega), f64ValRat_zero]
                              · have hne : c.val ≠ jF.val := fun h => hc (Fin.ext h)
                                simp only [hc, ↓reduceIte];
                                  rw [getD_set_ne b2 jF.val c.val 0#64 0#64 hne]
                            have hr3All : ∀ i : Fin P.n, f64IsFinite (r3.getD i.val 0#64) = true ∧
                                (f64ValRat (r3.getD i.val 0#64) - P.res (setCoord β2 jF 0) i).abs ≤
                                  tier2DriftBound T2.R (j2.toNat + 1) := by
                              intro i; have hfma := hFma i (by
                                dsimp only [Arg.val];
                                rwa [f64IsFinite_fneg]) (hr2Fin i)
                              have hd := hAxpyStep.2.2.2 i; rw [← hdiffEq, f64ValRat_zero] at hd
                              simp only [hdiffNZ, ↓reduceIte] at hd; rw [hfma]; exact hd
                            refine ⟨pk, r3, by omega, hr3L, hm3', ?_, ?_, hβ3Eq.symm ▸ hBoxNext, ?_,
                              fun i => (hr3All i).1, fun i => hβ3Eq.symm ▸ (hr3All i).2⟩
                            · intro c hc;
                                rw [hpkEq,
                                getD_set_ne b2 jF.val c.val 0#64 0#64 (by dsimp only [jF]; omega)];
                                exact hLoc2 c (by omega)
                            · intro c; rw [hpkEq]; by_cases hcj : c.val = jF.val
                              · rw [hcj, getD_set_self b2 jF.val 0#64 0#64 (by omega)];
                                  exact f64IsFinite_zero
                              · rw [getD_set_ne b2 jF.val c.val 0#64 0#64 hcj]; exact hβ2Fin c
                            · intro c hc0 hc1
                              change (fun c : Fin P.p => f64ValRat (pk.getD c.val 0#64)) c = 0
                              rw [hβ3Eq]; unfold setCoord; by_cases hcj : c = jF
                              · subst hcj; simp
                              · simp only [hcj, ↓reduceIte];
                                  have hne : c.val ≠ j2.toNat := fun h => hcj (Fin.ext h)
                                exact hZero2 c hc0 (by omega)
                        · fsteps
                  · tactic =>
                      have hdF : fcmpLeaf .ne .d diff 0#64 = false := by assumption
                      have hdiffZ : f64ValRat diff = 0 := by
                        by_cases hz : f64ValRat diff = 0; exact hz
                        exfalso;
                          have hc :=
                          (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mpr (by
                          rw [f64ValRat_zero];
                          exact hz)
                        rw [hc] at hdF; cases hdF
                      have holdZ : β2 jF = 0 := by
                        have h := hAxpyStep.2.2.1.mp (hdiffEq ▸ hdiffZ); rw [f64ValRat_zero] at h;
                          exact h.symm
                      have hβ3Eq : β2 = setCoord β2 jF 0 := by
                        funext c; unfold setCoord; by_cases hc : c = jF; subst hc; simp [holdZ];
                          simp [hc]
                      have hr3D : ∀ i : Fin P.n,
                        (f64ValRat (r2.getD i.val 0#64) - P.res β2 i).abs ≤
                        tier2DriftBound T2.R (j2.toNat + 1) := by
                        intro i; have hd := hAxpyStep.2.2.2 i; rw [← hdiffEq, f64ValRat_zero] at hd
                        simp only [hdiffZ, ↓reduceIte] at hd; rw [hβ3Eq]; exact hd.2
                      refine ⟨b2, r2, hb2L, hr2L, hm2, fun c hc =>
                        hLoc2 c (by omega), hβ2Fin, hBox2, ?_, hr2Fin, hr3D⟩
                      intro c hc0 hc1; by_cases hcj : c = jF; subst hcj; exact holdZ
                      have hne : c.val ≠ j2.toNat := fun h => hcj (Fin.ext h);
                        exact hZero2 c hc0 (by omega)
        · tactic =>
            have hj2Eq : j2.toNat = P.g1 gF := by
              have hnot : ¬j2.toNat < g1.toNat := (by assumption)
              omega
            rw [hj2Eq] at hLoc2 hZero2 hr2Drift
            have hβEq : (fun c : Fin P.p => f64ValRat (b2.getD c.val 0#64)) =
                P.setBlock gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) (fun _ => 0) := by
              funext c; unfold UnifiedProb.setBlock; by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
              · simp only [hr, and_self, ↓reduceIte]; exact hZero2 c hr.1 hr.2
              · simp only [hr, ↓reduceIte]; rw [hLoc2 c hr]
            have hDesc := t2_sgl_inactive_zero_descent P gF hLgGe hKind hgwPos hs0NB hSoftLe
            exact hQ.unbox md2 b2 r2 btL ml hb2L hr2L hbtL hm2 hLoc2 hβ2Fin hBox2 hr2Fin hr2Drift
              hZero2
              ⟨P.setNorm sInit gF 0, hβEq.symm ▸ hDesc.1, hDesc.2.1, hβEq.symm ▸ hDesc.2.2⟩

private def SglZLoop1Inv (probPtr stPtr g0 g1 LgW : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop)
    (unif zbox : Bool) (sSq j : BitVec 64) (ml : Mem 64) : Prop :=
  g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
  (g0.toNat < j.toNat → unif = false) ∧ zbox = true ∧
  ∃ btL : List (BitVec 64), btL.length = P.p ∧
    SglZMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R ml ∧
    (fcmpLeaf .gt .d LgW 0#64 = true →
      f64IsFinite sSq = true ∧ 0 ≤ f64ValRat sSq ∧
      ∃ sVec : RVec P.p,
        (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < j.toNat →
          (sVec k - ratSoftAsym (P.lamPos k) (P.lamNeg k)
            (f64ValRat LgW * f64ValRat (sb.betaWs.getD k.val 0#64) +
              P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) k)).abs ≤
            T2.R.δ_z + u64 * (T2.R.M_z + T2.R.δ_z)) ∧
        rangeSum (P.g0 gF) j.toNat (fun k =>
          ratSq (sVec k)) ≤ ((j.toNat - P.g0 gF : Nat) : Rat) * pow2Z 920 ∧
        ratPow (1 - u64) (j.toNat - P.g0 gF + 1) * rangeSum (P.g0 gF) j.toNat (fun k =>
          ratSq (sVec k)) -
          ((j.toNat - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq ∧
        f64ValRat sSq ≤ ratPow (1 + u64) (j.toNat - P.g0 gF +
          1) * rangeSum (P.g0 gF) j.toNat (fun k => ratSq (sVec k)) +
          ((j.toNat - P.g0 gF : Nat) : Rat) * (2 * eta64))

private theorem sglZ_loop1_post_gj_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g g0 g1 LgW gradNeg sSq tHiSq j gj : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {btL : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {J1 : Cont [.bool, .bool, f64, f64, i64]}
    {hg : g.toNat < P.effNg}
    (hVal : ValidatedProb ps pb P) (hbL : sb.betaWs.length = P.p) (hbtLL : btL.length = P.p)
    (hg0' : g0.toNat = P.g0 ⟨g.toNat, hg⟩) (hg1' : g1.toNat = P.g1 ⟨g.toNat, hg⟩)
    (hg0j : g0.toNat ≤ j.toNat) (hjLt : j.toNat < g1.toNat)
    (hgradEq : gradNeg = st.pBetaTmp + g0 * 8#64)
    (hLgF : f64IsFinite LgW = true) (hLgNN : 0 ≤ f64ValRat LgW) (hLgLe : f64ValRat LgW ≤ T2.R.L_max)
    (hβ0Fin : ∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true)
    (hβ0Bd : ∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ T2.R.M_β)
    (hgjSpec : fcmpLeaf .gt .d LgW 0#64 = true →
      f64IsFinite gj = true ∧
      (f64ValRat gj - P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64))
        ⟨j.toNat, Nat.lt_of_lt_of_le (hg1' ▸ hjLt) (P.g1_le_p ⟨g.toNat, hg⟩)⟩).abs ≤
        T2.R.δ_dot + T2.R.δ_drift)
    (hSsqInv : fcmpLeaf .gt .d LgW 0#64 = true →
      f64IsFinite sSq = true ∧ 0 ≤ f64ValRat sSq ∧
      ∃ sVec : RVec P.p,
        (∀ k : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ k.val → k.val < j.toNat →
          (sVec k - ratSoftAsym (P.lamPos k) (P.lamNeg k)
            (f64ValRat LgW * f64ValRat (sb.betaWs.getD k.val 0#64) +
              P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) k)).abs ≤
            T2.R.δ_z + u64 * (T2.R.M_z + T2.R.δ_z)) ∧
        rangeSum (P.g0 ⟨g.toNat, hg⟩) j.toNat (fun k => ratSq (sVec k)) ≤
          ((j.toNat - P.g0 ⟨g.toNat, hg⟩ : Nat) : Rat) * pow2Z 920 ∧
        ratPow (1 - u64) (j.toNat - P.g0 ⟨g.toNat, hg⟩ + 1) *
            rangeSum (P.g0 ⟨g.toNat, hg⟩) j.toNat (fun k => ratSq (sVec k)) -
          ((j.toNat - P.g0 ⟨g.toNat, hg⟩ : Nat) : Rat) * eta64 ≤ f64ValRat sSq ∧
        f64ValRat sSq ≤ ratPow (1 + u64) (j.toNat - P.g0 ⟨g.toNat, hg⟩ + 1) *
            rangeSum (P.g0 ⟨g.toNat, hg⟩) j.toNat (fun k => ratSq (sVec k)) +
          ((j.toNat - P.g0 ⟨g.toNat, hg⟩ : Nat) : Rat) * (2 * eta64))
    (hmL : SglZMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R ml)
    (ih1 : ∀ (ys : Tup Val [.bool, .bool, f64, f64, i64]) (m' : Mem 64),
      g1.toNat - ys.2.2.2.2.1.toNat < g1.toNat - j.toNat →
      SglZLoop1Inv probPtr stPtr g0 g1 LgW ps pb P T2 ⟨g.toNat, hg⟩ st sb R
        ys.1 ys.2.1 ys.2.2.1 ys.2.2.2.2.1 m' →
      J1 ys m') :
    wp Γ Q X
      (sglZLoop1PostGjSub probPtr stPtr g0 LgW gradNeg (J1, ()) sSq tHiSq j false true gj) ml := by
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hg0G : g0.toNat = P.g0 gF := hg0'
  have hg1G : g1.toNat = P.g1 gF := hg1'
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPp := hVal.2.1; have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF;
    have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg0Le : g0.toNat ≤ ps.p.toNat := by omega
  have hjp : j.toNat < P.p := by omega
  let jF : Fin P.p := ⟨j.toNat, hjp⟩
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
    have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  have hlpG : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD jF.val 0#64 :=
    getElem_eq_getD pb.lpWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
  have hlnG : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD jF.val 0#64 :=
    getElem_eq_getD pb.lnWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
  have hbG : sb.betaWs[j.toNat]'(by omega) = sb.betaWs.getD jF.val 0#64 :=
    getElem_eq_getD sb.betaWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
  subst hgradEq
  have hGL := sglZ_view_grad g0 hmL (by omega) hg0Le (by omega); clear hmL
  unfold sglZLoop1PostGjSub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk _ hpk hm1 p1 hp1Rel hzjRel; revert r hzjRel; intro zj hzjRel
      clear_value m1; clear hGL
      rw [hbG] at hp1Rel
      refine wp_join_same_eb (ts := [f64])
        (fun (sj, ()) => fcmpLeaf .gt .d LgW 0#64 = true →
          sj = sglSoftFl zj (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64))
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · tactic =>
                rename_i hSubRel; revert r hSubRel; intro rSub hSubRel; intro hLgGt
                have ⟨hgjF, hgjErr⟩ := hgjSpec hLgGt
                have hzs :=
                  sgl_zj_sj_pure T2.R hLgF hLgNN hLgLe (hβ0Fin jF) rfl hβ0Bd hgjF hgjErr hCj.1
                  hCj.2.1 hCj.2.2.1 hCj.2.2.2.1
                have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hzs.1
                rw [hp1Eq] at hzjRel
                have hzjEq := floatResultRel_eq_pack_of_res_not_nan hzjRel hzs.2.2.1
                have hzjDef : zj = f64Add (f64Mul LgW (sb.betaWs.getD jF.val 0#64)) gj := hzjEq
                have hgt : fcmpLeaf .gt .d zj (pb.lpWs[j.toNat]'(by omega)) = true := by assumption
                rw [hlpG] at hgt hSubRel
                have hltR := (fcmpLeaf_eq_rat_gt (hzjDef.symm ▸ hzs.2.2.2.1) hCj.1).mp hgt
                unfold sglSoftFl; rw [hgt]; simp only [↓reduceIte]
                exact floatResultRel_eq_pack_of_res_not_nan hSubRel
                  (hzjDef.symm ▸ hzs.2.2.2.2.2.2.2.1 (hzjDef ▸ hltR))
            · ftactic =>
                have hgtF : fcmpLeaf .gt .d zj (pb.lpWs[j.toNat]'(by omega)) =
                  false := by assumption
                rw [hlpG] at hgtF
                refine wp_join_same_eb (ts := [f64])
                  (fun (sj2, ()) => fcmpLeaf .gt .d LgW 0#64 = true →
                    sj2 =
                      (if fcmpLeaf .lt .d zj (pb.lnWs.getD jF.val 0#64 ^^^ ivSignMask) then f64Add
                      zj (pb.lnWs.getD jF.val 0#64) else 0#64))
                  (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          rename_i hAddRel; revert r hAddRel; intro rAdd hAddRel; intro hLgGt
                          have ⟨hgjF, hgjErr⟩ := hgjSpec hLgGt
                          have hzs :=
                            sgl_zj_sj_pure T2.R hLgF hLgNN hLgLe (hβ0Fin jF) rfl hβ0Bd hgjF hgjErr
                            hCj.1 hCj.2.1 hCj.2.2.1 hCj.2.2.2.1
                          have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hzs.1;
                            rw [hp1Eq] at hzjRel
                          have hzjEq := floatResultRel_eq_pack_of_res_not_nan hzjRel hzs.2.2.1
                          have hzjDef : zj = f64Add (f64Mul LgW (sb.betaWs.getD jF.val 0#64)) gj :=
                            hzjEq
                          have hlt : fcmpLeaf .lt .d zj (pb.lnWs[j.toNat]'(by omega) ^^^ ivSignMask)
                            = true := by assumption
                          rw [hlnG] at hlt hAddRel
                          have hltR : f64ValRat zj < -f64ValRat (pb.lnWs.getD jF.val 0#64) := by
                            rw [← f64ValRat_neg];
                              exact (fcmpLeaf_eq_rat_lt (hzjDef.symm ▸ hzs.2.2.2.1)
                              (by rw [f64IsFinite_fneg]; exact hCj.2.2.1)).mp hlt
                          rw [hlt]; simp only [↓reduceIte]
                          exact floatResultRel_eq_pack_of_res_not_nan hAddRel
                            (hzjDef.symm ▸ hzs.2.2.2.2.2.2.2.2.1 (hzjDef ▸ hltR))
                      · tactic =>
                          intro _;
                            have hltF : fcmpLeaf .lt .d zj (pb.lnWs[j.toNat]'(by omega) ^^^
                            ivSignMask) = false := by assumption
                          rw [hlnG] at hltF; rw [hltF]; rfl)
                  (fun _ (sj2, ()) hsj2 => by
                    peel_blocks; sym =>
                    fsteps_nogrp;
                    tactic => intro hLgGt; unfold sglSoftFl; rw [hgtF]; exact hsj2 hLgGt))
        (fun _ (sj, ()) hsjEq => ?_)
      peel_blocks; sym =>
        fsteps_nogrp
        ftactic =>
          rename_i sqS hsqSRel sSq' hsSqRel ha1Rel; revert r ha1Rel; intro a1 ha1Rel
          refine wp_join_same_eb (ts := [f64]) (fun _ => True)
            (fun _ _ => by sym => fsteps; all_goals tactic => trivial)
            (fun _ _ _ => ?_)
          peel_blocks; sym =>
            fsteps
            · tactic =>
                have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega);
                rw [hj1]; omega
            · tactic =>
                have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                have hpreL : (btL.take g0.toNat).length = g0.toNat :=
                  List.length_take_of_le (by omega)
                have hm1S : SglZMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs
                  (btL.take g0.toNat ++ pk) R m1 :=
                  sglZ_of_grad g0 (sep_cast hm1 (by sep_perm)) hpreL hg0Le (by omega)
                refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, fun _ => rfl, rfl,
                  btL.take g0.toNat ++ pk, by
                    rw [List.length_append, hpreL, hpk, List.length_drop,
                    hbtLL]; omega, hm1S, fun hLgGt => ?_⟩
                obtain ⟨hsSqF, hsSqNN, sVec, hsVecErr, hSsBd, hSsLo, hSsHi⟩ := hSsqInv hLgGt
                have ⟨hgjF, hgjErr⟩ := hgjSpec hLgGt
                have hzs :=
                  sgl_zj_sj_pure T2.R hLgF hLgNN hLgLe (hβ0Fin jF) rfl hβ0Bd hgjF hgjErr hCj.1
                  hCj.2.1 hCj.2.2.1 hCj.2.2.2.1
                have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hzs.1;
                  rw [hp1Eq] at hzjRel
                have hzjEq := floatResultRel_eq_pack_of_res_not_nan hzjRel hzs.2.2.1
                have hzjDef : zj = f64Add (f64Mul LgW (sb.betaWs.getD jF.val 0#64)) gj := hzjEq
                have hsjW := hsjEq hLgGt
                have hssS := sgl_sumSq_step_pure (v := sj) (k :=
                  j.toNat - P.g0 gF) (by omega) hsSqF hsSqNN
                  (by rw [hsjW, hzjDef]; exact hzs.2.2.2.2.2.2.2.2.2.1)
                  (by rw [hsjW, hzjDef]; exact hzs.2.2.2.2.2.2.2.2.2.2.2.2.2)
                  (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) hSsBd hSsLo hSsHi
                have hsqSEq := floatResultRel_eq_pack_of_res_not_nan hsqSRel hssS.1;
                  rw [hsqSEq] at hsSqRel
                have hsSq'Eq := floatResultRel_eq_pack_of_res_not_nan hsSqRel hssS.2.2.2.1
                let sVec' : RVec P.p := fun k => if k = jF then f64ValRat sj else sVec k
                have hSsEq : rangeSum (P.g0 gF) (j.toNat + 1) (fun k => ratSq (sVec' k)) =
                    rangeSum (P.g0 gF) j.toNat (fun k =>
                      ratSq (sVec k)) + ratSq (f64ValRat sj) := by
                  rw [rangeSum_step (by omega) hjp]
                  have h1 : rangeSum (P.g0 gF) j.toNat (fun k =>
                    ratSq (sVec' k)) = rangeSum (P.g0 gF) j.toNat (fun k => ratSq (sVec k)) :=
                    rangeSum_congr fun k _ hk1 => by
                      dsimp only [sVec']; split;
                      (rename_i he; subst he; dsimp only [jF] at hk1; omega); rfl
                  rw [h1]; dsimp only [sVec', jF]; simp
                rw [hj1, show j.toNat + 1 - P.g0 gF = (j.toNat - P.g0 gF) + 1 by omega]
                refine ⟨hsSq'Eq ▸ hssS.2.2.2.2.1, hsSq'Eq ▸ hssS.2.2.2.2.2.1, sVec',
                  fun k hk0 hk1 => ?_,
                  hSsEq ▸ hssS.2.2.2.2.2.2.2.1, hSsEq ▸ hsSq'Eq ▸ hssS.2.2.2.2.2.2.2.2.1,
                    hSsEq ▸ hsSq'Eq ▸ hssS.2.2.2.2.2.2.2.2.2⟩
                by_cases hkj : k = jF
                · subst hkj; dsimp only [sVec']; simp only [↓reduceIte, hsjW, hzjEq];
                    exact hzs.2.2.2.2.2.2.2.2.2.2.2.1
                · dsimp only [sVec']; simp only [hkj, ↓reduceIte]
                  have hne : k.val ≠ j.toNat := fun h => hkj (Fin.ext h);
                    exact hsVecErr k hk0 (by omega)

private theorem sglZ_main_exit_entry_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g gw LgW rho0 sSq sNorm tHi : BitVec 64}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P) {sb : VsolvBufs} {ml : Mem 64}
    {Jex : Cont [f64, f64]} {hg : g.toNat < P.effNg}
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩)
    (hsNormRel : floatResultRel .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d sSq)) sNorm)
    (hSnormFn : ∀ sVec : RVec P.p,
      (∀ k : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ k.val → k.val < P.g1 ⟨g.toNat, hg⟩ →
        (sVec k - ratSoftAsym (P.lamPos k) (P.lamNeg k)
          (f64ValRat LgW * f64ValRat (sb.betaWs.getD k.val 0#64) +
            P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) k)).abs ≤
          T2.R.δ_z + u64 * (T2.R.M_z + T2.R.δ_z)) →
      rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun k => ratSq (sVec k)) ≤
        ratSq (P.gWeight ⟨g.toNat, hg⟩ - (1 / 2) * T2.δ_sc) ∧
      ∀ sSqW : BitVec 64, f64IsFinite sSqW = true → 0 ≤ f64ValRat sSqW →
        f64ValRat sSqW ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) *
          rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun k => ratSq (sVec k)) +
          16 * ((P.p : Rat) + 1) * eta64 →
        f64IsFinite (f64Sqrt sSqW) = true ∧ f64ValRat (f64Sqrt sSqW) ≤ P.gWeight ⟨g.toNat, hg⟩)
    (hSsqInv : fcmpLeaf .gt .d LgW 0#64 = true →
      f64IsFinite sSq = true ∧ 0 ≤ f64ValRat sSq ∧
      ∃ sVec : RVec P.p,
        (∀ k : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ k.val → k.val < P.g1 ⟨g.toNat, hg⟩ →
          (sVec k - ratSoftAsym (P.lamPos k) (P.lamNeg k)
            (f64ValRat LgW * f64ValRat (sb.betaWs.getD k.val 0#64) +
              P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) k)).abs ≤
            T2.R.δ_z + u64 * (T2.R.M_z + T2.R.δ_z)) ∧
        rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun k => ratSq (sVec k)) ≤
          ((P.g1 ⟨g.toNat, hg⟩ - P.g0 ⟨g.toNat, hg⟩ : Nat) : Rat) * pow2Z 920 ∧
        ratPow (1 - u64) (P.g1 ⟨g.toNat, hg⟩ - P.g0 ⟨g.toNat, hg⟩ + 1) *
            rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun k => ratSq (sVec k)) -
          ((P.g1 ⟨g.toNat, hg⟩ - P.g0 ⟨g.toNat, hg⟩ : Nat) : Rat) * eta64 ≤ f64ValRat sSq ∧
        f64ValRat sSq ≤ ratPow (1 + u64) (P.g1 ⟨g.toNat, hg⟩ - P.g0 ⟨g.toNat, hg⟩ + 1) *
            rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun k => ratSq (sVec k)) +
          ((P.g1 ⟨g.toNat, hg⟩ - P.g0 ⟨g.toNat, hg⟩ : Nat) : Rat) * (2 * eta64))
    (hJex : ∀ xs, xs.1 = 0#64 ∧ xs.2.1 = 0#64 → Jex xs ml) :
    wp Γ Q X (sglZMainExitEntrySub probPtr stPtr g gw LgW rho0 false true sNorm tHi (Jex,
      ())) ml := by
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hpM := P.hp.2; have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  unfold sglZMainExitEntrySub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same_eb (ts := [f64]) (fun (ts, ()) => ts = 0#64)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hLgGt : fcmpLeaf .gt .d LgW 0#64 = true := by assumption
                obtain ⟨hsSqF, hsSqNN, sVec, hsVecErr, _, _, hSsHi⟩ := hSsqInv hLgGt
                have hpowLe := sglZ_ratPow_le_16pu (p := P.p) (k :=
                  P.g1 gF - P.g0 gF + 1) (by omega) hpM
                have hszLeP1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64) ≤
                  16 * ((P.p : Rat) + 1) * eta64 := by
                  have h1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) + 1 := by
                    have := Rat.natCast_le_natCast.mpr (show P.g1 gF - P.g0 gF ≤ P.p by omega);
                      grind
                  have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt eta64_pos)
                  have := Rat.mul_nonneg (by
                    have := Rat.natCast_nonneg (a := P.p);
                    grind : 0 ≤ (P.p : Rat) + 1) (Rat.le_of_lt eta64_pos); grind
                have hSsUb : f64ValRat sSq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) *
                    rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
                      ratSq (sVec k)) + 16 * ((P.p : Rat) + 1) * eta64 := by
                  have hm := Rat.mul_le_mul_of_nonneg_right hpowLe
                    (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f := fun k =>
                      ratSq (sVec k)) fun _ _ _ => ratSq_nonneg _)
                  grind
                have ⟨hsNormF, hsNormLe⟩ := (hSnormFn sVec hsVecErr).2 sSq hsSqF hsSqNN hSsUb
                have hsNormEq : sNorm = f64Sqrt sSq :=
                  floatResultRel_eq_pack_of_res_not_nan hsNormRel (fsqrt_finite_of_nonneg hsSqF
                    hsSqNN).1
                have hsLeGwBv : fcmpLeaf .le .d sNorm gw = true :=
                  (fcmpLeaf_eq_rat_le (hsNormEq.symm ▸ hsNormF) hgwF).mpr (by
                    rw [hsNormEq, hgwV];
                    exact hsNormLe)
                refine wp_join0_same_eb False
                  (fun _ _ => by sym => fsteps_nogrp; tactic => rfl)
                  (fun _ hF => False.elim hF)
            · tactic => rfl)
        (fun _ (ts, ()) hts => by peel_blocks; sym => fsteps_nogrp; tactic => exact ⟨rfl, hts⟩)

private theorem sglZ_main_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g g0 g1 gw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    {hg : g.toNat < P.effNg} {sInit : Fin P.effNg → Rat}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hVal : ValidatedProb ps pb P) (hbL : sb.betaWs.length = P.p) (hrL : sb.rWs.length = P.n)
    (hbtL : sb.betaTmpWs.length = P.p) (hgfL : sb.gfrobWs.length = P.effNg)
    (hg0 : g0.toNat = P.g0 ⟨g.toNat, hg⟩) (hg1 : g1.toNat = P.g1 ⟨g.toNat, hg⟩)
    (hKind : P.gKind ⟨g.toNat, hg⟩ = .groupSgl) (hgwPos : 0 < P.gWeight ⟨g.toNat, hg⟩)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩)
    (hs0 : T2.sStar ⟨g.toNat, hg⟩ = 0) (hgfrob : GrpFrobOk P T2.R.M_X sb.gfrobWs)
    (hβ0Fin : ∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true)
    (hβ0Bd : ∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ T2.R.M_β)
    (hBox0 : P.BoxFeas (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)))
    (hs0NB : P.NormBounds (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) sInit)
    (hr0Fin : ∀ i : Fin P.n, f64IsFinite (sb.rWs.getD i.val 0#64) = true)
    (hr0Drift : ∀ i : Fin P.n,
      (f64ValRat (sb.rWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound T2.R (P.g0 ⟨g.toNat, hg⟩))
    (hβNear : normSq (vecSub (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hsz2 : 2 ≤ P.g1 ⟨g.toNat, hg⟩ - P.g0 ⟨g.toNat, hg⟩)
    (hm0 : SglZMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem)
    (hQBox : BoxP (∀ (md : BitVec 64) (b' r' bt' : List (BitVec 64)) (ml : Mem 64),
      b'.length = P.p → r'.length = P.n → bt'.length = P.p →
      SglZMem probPtr stPtr ps pb st sb b' r' bt' R ml →
      let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
      let β' : RVec P.p := fun c => f64ValRat (b'.getD c.val 0#64)
      (∀ c : Fin P.p, ¬(P.g0 ⟨g.toNat, hg⟩ ≤ c.val ∧ c.val < P.g1 ⟨g.toNat, hg⟩) →
        b'.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) →
      (∀ c : Fin P.p, f64IsFinite (b'.getD c.val 0#64) = true) → P.BoxFeas β' →
      (∀ i : Fin P.n, f64IsFinite (r'.getD i.val 0#64) = true) →
      (∀ i : Fin P.n, (f64ValRat (r'.getD i.val 0#64) - P.res β' i).abs ≤
        tier2DriftBound T2.R (P.g1 ⟨g.toNat, hg⟩)) →
      (∀ j : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ j.val → j.val < P.g1 ⟨g.toNat, hg⟩ → β' j = 0) →
      (∃ s' : Fin P.effNg → Rat, P.NormBounds β' s' ∧ (∀ g',
        g' ≠ ⟨g.toNat, hg⟩ → s' g' = sInit g') ∧
        P.unifiedObj β' s' ≤ P.unifiedObj β0 sInit) →
      Q (md, ()) ml)) :
    wp Γ Q X (sglZMainSub probPtr stPtr g ps.n g0 g1 gw) mem := by
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hg0' : g0.toNat = P.g0 gF := hg0
  have hg1' : g1.toNat = P.g1 gF := hg1
  have hsz2' : 2 ≤ P.g1 gF - P.g0 gF := hsz2
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPp := hVal.2.1; have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF;
    have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg0p : g0.toNat < P.p := by omega
  have hg0Le : g0.toNat ≤ ps.p.toNat := by omega
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
    have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold sglZMainSub
  have hG0 := sglZ_view_grad g0 hm0 (by omega) hg0Le (by omega)
  have hgltEff : g.toNat < sb.gfrobWs.length := hgfL.symm ▸ hg
  have hLgG : sb.gfrobWs[g.toNat]'hgltEff = sb.gfrobWs.getD gF.val 0#64 :=
    getElem_eq_getD sb.gfrobWs 0#64 (i := g.toNat) (j := g.toNat) hgltEff rfl
  have hgf := hgfrob.2 gF
  let LgW := sb.gfrobWs.getD gF.val 0#64
  have hLgF : f64IsFinite LgW = true := hgf.1
  have hLgGe : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ f64ValRat LgW := hgf.2.1
  have hLgNN : 0 ≤ f64ValRat LgW :=
    Rat.le_trans (rangeSum_nonneg fun _ _ _ => normSq_nonneg _) hLgGe
  have hLgLe : f64ValRat LgW ≤ T2.R.L_max := Rat.le_trans hgf.2.2 T2.R.hLmaxGe
  have hLgLt0F : fcmpLeaf .lt .d (sb.gfrobWs[g.toNat]'hgltEff) 0#64 = false := by
    rw [hLgG]; by_cases ht : fcmpLeaf .lt .d LgW 0#64 = true
    · exfalso; have h := (fcmpLeaf_eq_rat_lt hLgF f64IsFinite_zero).mp ht; rw [f64ValRat_zero] at h;
        grind
    · cases h : fcmpLeaf .lt .d LgW 0#64; rfl; exact absurd h ht
  have hLgFinE : (sb.gfrobWs[g.toNat]'hgltEff &&& 9218868437227405312#64) ≠
    9218868437227405312#64 :=
    (f64IsFinite_iff_expMask _).mp (hLgG.symm ▸ hLgF)
  have ⟨hZeroBox, hExactSoft, hSnormFn⟩ :=
    t2_sgl_inactive_snorm_le_gw T2 gF hKind hgwPos hs0 hLgNN hLgLe hβNear hIdentFp
  have hSoftLeGw : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
    ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k)
      (f64ValRat LgW * f64ValRat (sb.betaWs.getD k.val 0#64) +
        P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) k))) ≤ ratSq (P.gWeight gF) := by
    have hδPos := T2.hsc.1
    have hδLe : T2.δ_sc ≤ P.gWeight gF := by
      rcases ((T2.hsc.2.2.2.2 gF).2 hKind hgwPos).2 with hge | ⟨_, h1, _⟩ <;> grind
    have h1 : ratSq (P.gWeight gF - (3 / 4) * T2.δ_sc) ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (by grind), rat_abs_of_nn (Rat.le_of_lt hgwPos)];
        grind)
    exact Rat.le_trans hExactSoft h1
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1 (`j < g1`): `unif` becomes `false` on `j = g0`, `zbox = true`, `sSq` tracks `∑ sj²`!
      refine wp_loop_inv (ts := [.bool, .bool, f64, f64, i64])
        (fun (unif, zbox, sSq, _, j, ()) ml =>
          SglZLoop1Inv probPtr stPtr g0 g1 LgW ps pb P T2 gF st sb R unif zbox sSq j ml)
        (fun (_, _, _, _, j, ()) _ => g1.toNat - j.toNat)
        (fun J1 hJ1 => by
          sym =>
            fsteps
            tactic =>
              refine ⟨Nat.le_refl _, by omega, fun h =>
                by omega, rfl, sb.betaTmpWs, hbtL, hm0, fun _ => ?_⟩
              refine ⟨f64IsFinite_zero,
                by
                rw [show f64ValRat (0 : BitVec 64) = 0 from f64ValRat_zero];
                decide, fun _ => 0, fun _ h1 h2 => by omega, ?_, ?_, ?_⟩
              · rw [hg0', rangeSum_empty, Nat.sub_self]; grind
              · rw [hg0', rangeSum_empty, Nat.sub_self,
                  show f64ValRat (0 : BitVec 64) = 0 from f64ValRat_zero]; grind
              · rw [hg0', rangeSum_empty, Nat.sub_self,
                  show f64ValRat (0 : BitVec 64) = 0 from f64ValRat_zero]; grind)
        (fun J1 (unif, zbox, sSq, tHiSq, j, ()) ml hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hg0j, hjg1, hUnifF, hZboxT, btL, hbtLL, hmL, hSsqInv⟩
      subst hZboxT
      have hGL := sglZ_view_grad g0 hmL (by omega) hg0Le (by omega); clear hG0 hm0
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hjp : j.toNat < P.p := by omega
            let jF : Fin P.p := ⟨j.toNat, hjp⟩
            have hCj := hCoord jF
            have hloG : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD jF.val 0#64 :=
              getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hhiG : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD jF.val 0#64 :=
              getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hloFin : f64IsFinite (pb.loWs.getD jF.val 0#64) = true ∧
              f64ValRat (pb.loWs.getD jF.val 0#64) = T2.loVal jF := by
              have hD := hCj.2.2.2.2.2.2.1; rw [T2.hlo jF] at hD; unfold decodeLoBound at hD
              by_cases hf : f64IsFinite (pb.loWs.getD jF.val 0#64) = true
              · simp only [hf, ↓reduceIte, Option.some.injEq] at hD; exact ⟨hf, hD⟩
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hD; split at hD <;> cases hD
            have hhiFin : f64IsFinite (pb.hiWs.getD jF.val 0#64) = true ∧
              f64ValRat (pb.hiWs.getD jF.val 0#64) = T2.hiVal jF := by
              have hD := hCj.2.2.2.2.2.2.2; rw [T2.hhi jF] at hD; unfold decodeHiBound at hD
              by_cases hf : f64IsFinite (pb.hiWs.getD jF.val 0#64) = true
              · simp only [hf, ↓reduceIte, Option.some.injEq] at hD; exact ⟨hf, hD⟩
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hD; split at hD <;> cases hD
            have hzbJ := hZeroBox jF (by dsimp only [jF]; omega) (by dsimp only [jF]; omega)
            have hloFinE : (pb.loWs[j.toNat]'(by omega) &&& 9218868437227405312#64) ≠
              9218868437227405312#64 :=
              (f64IsFinite_iff_expMask _).mp (hloG.symm ▸ hloFin.1)
            have hloGt0F : fcmpLeaf .gt .d (pb.loWs[j.toNat]'(by omega)) 0#64 = false := by
              rw [hloG]; by_cases ht : fcmpLeaf .gt .d (pb.loWs.getD jF.val 0#64) 0#64 = true
              · exfalso; have h := (fcmpLeaf_gt_zero_iff hloFin.1).mp ht; rw [hloFin.2] at h; grind
              · cases h : fcmpLeaf .gt .d (pb.loWs.getD jF.val 0#64) 0#64; rfl; exact absurd h ht
            have hhiLt0F : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = false := by
              rw [hhiG]; by_cases ht : fcmpLeaf .lt .d (pb.hiWs.getD jF.val 0#64) 0#64 = true
              · exfalso; have h := (fcmpLeaf_lt_zero_iff hhiFin.1).mp ht; rw [hhiFin.2] at h; grind
              · cases h : fcmpLeaf .lt .d (pb.hiWs.getD jF.val 0#64) 0#64; rfl; exact absurd h ht
            refine wp_join_same_eb (ts := [.bool]) (fun (unif', ()) => unif' = false)
              (fun _ _ => by sym => fsteps_nogrp; all_goals tactic => rfl)
              (fun _ (unif', ()) hunif'F => ?_)
            dsimp only [Blocks.get]; subst hunif'F
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_same_eb (ts := [.bool]) (fun (zbox', ()) => zbox' = true)
                  (fun _ _ => by sym => fsteps_nogrp; tactic => rfl)
                  (fun _ (zbox', ()) hzbox'T => ?_)
                dsimp only [Blocks.get]; subst hzbox'T
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_same_eb (ts := [f64])
                      (fun (gj, ()) => fcmpLeaf .gt .d LgW 0#64 = true →
                        f64IsFinite gj = true ∧ (f64ValRat gj - P.corr (fun c =>
                          f64ValRat (sb.betaWs.getD c.val 0#64)) jF).abs ≤ T2.R.δ_dot +
                          T2.R.δ_drift)
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine dot_sglZ_wp hDot rfl hmL hVal hjp hrL fun dotVal hD => ?_
                              sym =>
                                fsteps; tactic =>
                                intro _
                                have hdotPre := tier2_dot_precond_corr T2.R (j :=
                                  jF) (by omega) hβ0Bd hr0Drift
                                have ⟨hgjF, hgjDot⟩ := hD hr0Fin hdotPre.2.1
                                refine ⟨hgjF, ?_⟩
                                have ht :=
                                  rat_abs_add_le (f64ValRat dotVal - dot (P.col jF) (fun i =>
                                  f64ValRat (sb.rWs.getD i.val 0#64)))
                                  (dot (P.col jF) (fun i =>
                                    f64ValRat (sb.rWs.getD i.val 0#64)) - P.corr (fun c =>
                                    f64ValRat (sb.betaWs.getD c.val 0#64)) jF)
                                have := hdotPre.2.2.1; have := hdotPre.2.2.2; grind
                          · tactic =>
                              intro hgt;
                              have hf : fcmpLeaf .gt .d (sb.gfrobWs[g.toNat]'hgltEff) 0#64 =
                              false := (by assumption); rw [hLgG, hgt] at hf; cases hf)
                      (fun _ (gj, ()) hgjSpec => ?_)
                    dsimp only [Blocks.get]
                    rw [show sb.gfrobWs[g.toNat]'hgltEff = LgW from hLgG]
                    exact sglZ_loop1_post_gj_wp T2 hVal hbL hbtLL hg0' hg1' hg0j hjLt rfl
                      hLgF hLgNN hLgLe hβ0Fin hβ0Bd hgjSpec hSsqInv hmL ih1
        · -- Exit Loop 1 (`j = g1`): `unif = false`, `zbox = true`, `sNorm ≤ gw`!
          ftactic =>
            have hjEq : j.toNat = P.g1 gF := by
              have hnot : ¬j.toNat < g1.toNat := (by assumption)
              omega
            have hunifFalse : unif = false := hUnifF (by omega)
            subst hunifFalse; clear hGL
            rw [hjEq] at hSsqInv
            rename_i sNorm hsNormRel htHiRel; revert r htHiRel; intro tHi htHiRel
            rw [show sb.gfrobWs[g.toNat]'hgltEff = LgW from hLgG]
            refine wp_join_same_eb (ts := [f64, f64]) (fun (sc, ts, ()) => sc = 0#64 ∧ ts = 0#64)
              (fun Jex hJex => by
                change wp Γ Q X (sglZMainExitEntrySub probPtr stPtr g gw LgW
                  (pb.rhoWs[g0.toNat]'(by omega)) false true sNorm tHi (Jex, ())) ml
                exact sglZ_main_exit_entry_wp T2 hgwF hgwV hsNormRel hSnormFn hSsqInv hJex)
              (fun _ (sc, ts, ()) ⟨hsc0, hts0⟩ => ?_)
            dsimp only [Blocks.get]; subst hsc0; subst hts0
            exact sglZ_loop2_wp T2 gF hAxpy hVal hbL hrL hbtLL hg0 hg1 hKind hgwPos
              hLgGe hSoftLeGw hZeroBox hβ0Fin hBox0 hs0NB hr0Fin hr0Drift hmL hQBox

private theorem sglZ_singleton_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g g0 g1 gw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    {hg : g.toNat < P.effNg} {sInit : Fin P.effNg → Rat}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hVal : ValidatedProb ps pb P) (hbL : sb.betaWs.length = P.p) (hrL : sb.rWs.length = P.n)
    (hbtL : sb.betaTmpWs.length = P.p) (hcn2L : sb.cn2Ws.length = P.p)
    (hg0 : g0.toNat = P.g0 ⟨g.toNat, hg⟩) (hg1 : g1.toNat = P.g1 ⟨g.toNat, hg⟩)
    (hKind : P.gKind ⟨g.toNat, hg⟩ = .groupSgl) (hgwPos : 0 < P.gWeight ⟨g.toNat, hg⟩)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩)
    (hs0 : T2.sStar ⟨g.toNat, hg⟩ = 0) (hcn2 : ColNorm2Tier2Ok P sb.cn2Ws)
    (hβ0Fin : ∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true)
    (hβ0Bd : ∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ T2.R.M_β)
    (hBox0 : P.BoxFeas (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)))
    (hs0NB : P.NormBounds (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) sInit)
    (hr0Fin : ∀ i : Fin P.n, f64IsFinite (sb.rWs.getD i.val 0#64) = true)
    (hr0Drift : ∀ i : Fin P.n,
      (f64ValRat (sb.rWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound T2.R (P.g0 ⟨g.toNat, hg⟩))
    (hβNear : normSq (vecSub (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hsz1 : P.g1 ⟨g.toNat, hg⟩ - P.g0 ⟨g.toNat, hg⟩ = 1)
    (hm0 : SglZMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem)
    (hQBox : BoxP (∀ (md : BitVec 64) (b' r' bt' : List (BitVec 64)) (ml : Mem 64),
      b'.length = P.p → r'.length = P.n → bt'.length = P.p →
      SglZMem probPtr stPtr ps pb st sb b' r' bt' R ml →
      let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
      let β' : RVec P.p := fun c => f64ValRat (b'.getD c.val 0#64)
      (∀ c : Fin P.p, ¬(P.g0 ⟨g.toNat, hg⟩ ≤ c.val ∧ c.val < P.g1 ⟨g.toNat, hg⟩) →
        b'.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) →
      (∀ c : Fin P.p, f64IsFinite (b'.getD c.val 0#64) = true) → P.BoxFeas β' →
      (∀ i : Fin P.n, f64IsFinite (r'.getD i.val 0#64) = true) →
      (∀ i : Fin P.n, (f64ValRat (r'.getD i.val 0#64) - P.res β' i).abs ≤
        tier2DriftBound T2.R (P.g1 ⟨g.toNat, hg⟩)) →
      (∀ j : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ j.val → j.val < P.g1 ⟨g.toNat, hg⟩ → β' j = 0) →
      (∃ s' : Fin P.effNg → Rat, P.NormBounds β' s' ∧ (∀ g',
        g' ≠ ⟨g.toNat, hg⟩ → s' g' = sInit g') ∧
        P.unifiedObj β' s' ≤ P.unifiedObj β0 sInit) →
      Q (md, ()) ml)) :
    wp Γ Q X (sglZSingSub probPtr stPtr ps.n g0 gw) mem := by
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hg0' : g0.toNat = P.g0 gF := hg0
  have hg1' : g1.toNat = P.g1 gF := hg1
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPp := hVal.2.1; have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF;
    have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg0p : g0.toNat < P.p := by omega
  have hg0Le : g0.toNat ≤ ps.p.toNat := by omega
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
    have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hColX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let j0 : Fin P.p := ⟨g0.toNat, hg0p⟩
  unfold sglZSingSub
  have hG0 := sglZ_view_grad g0 hm0 (by omega) hg0Le (by omega)
  have hcn2G : sb.cn2Ws[g0.toNat]'(by omega) = sb.cn2Ws.getD j0.val 0#64 :=
    getElem_eq_getD sb.cn2Ws 0#64 (i := g0.toNat) (j := g0.toNat) (by omega) rfl
  have hbG : sb.betaWs[g0.toNat]'(by omega) = sb.betaWs.getD j0.val 0#64 :=
    getElem_eq_getD sb.betaWs 0#64 (i := g0.toNat) (j := g0.toNat) (by omega) rfl
  have hrhoG : pb.rhoWs[g0.toNat]'(by omega) = pb.rhoWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.rhoWs 0#64 (i := g0.toNat) (j := g0.toNat) (by omega) rfl
  have hlpG : pb.lpWs[g0.toNat]'(by omega) = pb.lpWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.lpWs 0#64 (i := g0.toNat) (j := g0.toNat) (by omega) rfl
  have hlnG : pb.lnWs[g0.toNat]'(by omega) = pb.lnWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.lnWs 0#64 (i := g0.toNat) (j := g0.toNat) (by omega) rfl
  have hloG : pb.loWs[g0.toNat]'(by omega) = pb.loWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.loWs 0#64 (i := g0.toNat) (j := g0.toNat) (by omega) rfl
  have hhiG : pb.hiWs[g0.toNat]'(by omega) = pb.hiWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.hiWs 0#64 (i := g0.toNat) (j := g0.toNat) (by omega) rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i haJRel; revert r haJRel; intro aJ haJRel; rw [hcn2G, hrhoG] at haJRel
      refine dot_sglZ_wp hDot rfl hm0 hVal hg0p hrL fun dotVal hDotRes => ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i lj2b hlj2bRel cJ hcJRel lpEff hlpRel hlnRel; revert r hlnRel; intro lnEff hlnRel
          rw [hcn2G, hbG] at hlj2bRel; rw [hlpG] at hlpRel; rw [hlnG] at hlnRel
          have hC0 := hCoord j0
          have hdotPre := tier2_dot_precond_corr T2.R (j :=
            j0) (by omega) hβ0Bd (hg0.symm ▸ hr0Drift)
          have ⟨hdotF, hdotErr⟩ := hDotRes hr0Fin hdotPre.2.1
          have hcn2j := hcn2.2 j0
          have hlj2F := hcn2j.1
          have hcolLe : P.colSq j0 ≤ (P.n : Rat) * ratSq T2.R.M_X := by
            unfold UnifiedProb.colSq normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
            exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
              rw [rat_abs_of_nn T2.R.hMX];
              exact T2.R.hX i j0)
          have hpow := tier2_pow2_bounds T2.R
          have hlj2Ub : f64ValRat (sb.cn2Ws.getD j0.val 0#64) ≤ pow2Z 223 := by
            have h1 : P.colSq j0 ≤ T2.R.c_max := by
              unfold Tier2BlockRegime.c_max; have := T2.R.hMρ;
              have := T2.R.hMw; grind
            have h2 : 2 * (P.n : Rat) * u64 * P.colSq j0 + 2 * (P.n : Rat) * eta64 ≤
              T2.R.δ_col := by
              unfold Tier2BlockRegime.δ_col
              have := Rat.mul_le_mul_of_nonneg_left hcolLe (Rat.mul_nonneg (by
                have :=
                Rat.natCast_nonneg (a := P.n); grind : 0 ≤ 2 * (P.n : Rat)) (Rat.le_of_lt u64_pos))
              have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
              have :=
                Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
                P.n)) (Rat.le_of_lt u64_pos)) (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
                P.n)) (ratSq_nonneg T2.R.M_X))
              grind
            have hErr := rat_abs_le_iff.mp hcn2j.2.2
            exact Rat.le_trans (by grind : f64ValRat _ ≤ T2.R.c_max + T2.R.δ_col)
              (pow2Z_sum_le_z hpow.2.2.2.1 hpow.2.2.2.2.2.2.1 (k := 222) (c :=
                223) (by omega) (by omega) (by omega))
          have hlj2bNO := fmul_nearestOrOverflow hlj2F (hβ0Fin j0)
          have hlj2bF : f64IsFinite (f64Mul (sb.cn2Ws.getD j0.val 0#64)
            (sb.betaWs.getD j0.val 0#64)) = true := by
            refine f64IsFinite_of_nearestOrOverflow_lt hlj2bNO.2 (pow2Z_le_lt_maxFinP_1000 (e :=
              950) ?_ (by omega))
            rw [rat_abs_mul]
            have hm :=
              pow2Z_mul_le_z (rat_abs_nonneg _) (rat_abs_nonneg _) (by
              rw [rat_abs_of_nn hcn2j.2.1];
              exact hlj2Ub) (Rat.le_trans (hβ0Bd j0) T2.R.hNoOverflow.2.2.1)
              (by omega : (223 : Int) + 100 ≤ 323)
            exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
          have hlj2bEq := floatResultRel_eq_pack_of_res_not_nan hlj2bRel hlj2bNO.1
          rw [hlj2bEq] at hcJRel
          have hcJNO := fadd_nearestOrOverflow hdotF hlj2bF
          have hcJF : f64IsFinite (f64Add dotVal (f64Mul (sb.cn2Ws.getD j0.val 0#64)
            (sb.betaWs.getD j0.val 0#64))) = true := by
            refine f64IsFinite_of_nearestOrOverflow_lt hcJNO.2 (pow2Z_le_lt_maxFinP_1000 (e :=
              950) ?_ (by omega))
            have hdAbs : (f64ValRat dotVal).abs ≤ pow2Z 900 := by
              have h1 := rat_abs_add_le (f64ValRat dotVal - dot (P.col j0) (fun i =>
                f64ValRat (sb.rWs.getD i.val 0#64)))
                (dot (P.col j0) (fun i => f64ValRat (sb.rWs.getD i.val 0#64)))
              rw [show f64ValRat dotVal - dot (P.col j0) (fun i =>
                f64ValRat (sb.rWs.getD i.val 0#64)) +
                  dot (P.col j0) (fun i =>
                    f64ValRat (sb.rWs.getD i.val 0#64)) = f64ValRat dotVal by grind] at h1
              have h2 := finSum_abs_le_l1 (fun i : Fin P.n =>
                P.X i j0 * f64ValRat (sb.rWs.getD i.val 0#64))
              unfold l1Norm at h2; unfold dot UnifiedProb.col at h1 hdotErr
              have h3 := hdotPre.2.1
              have hnu : 2 * (P.n : Rat) * u64 ≤ 1 := by
                have hn20 := dim_le_pow2Z20_z P.hn.2
                have h2n : 2 * (P.n : Rat) ≤ pow2Z 21 := by
                  have := Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 2);
                  rwa [← pow2Z_add_one 20] at this
                have hm := pow2Z_mul_le_z (by
                  have := Rat.natCast_nonneg (a := P.n);
                  grind) (Rat.le_of_lt u64_pos) h2n u64_le_pow2Z_z (by omega : (21 : Int) + (-53) ≤
                  0)
                rwa [pow2Z_zero] at hm
              have hm := Rat.mul_le_mul_of_nonneg_right hnu
                (finSum_nonneg (f := fun i : Fin P.n =>
                  (P.X i j0 * f64ValRat (sb.rWs.getD i.val 0#64)).abs) fun _ => rat_abs_nonneg _)
              have := pow2Z_pos 900; grind
            have hb2Abs :
              (f64ValRat (f64Mul (sb.cn2Ws.getD j0.val 0#64) (sb.betaWs.getD j0.val 0#64))).abs ≤
              pow2Z 400 := by
              have hm := fmul_mixedRnErr hlj2F (hβ0Fin j0) hlj2bF; unfold MixedRnErr at hm
              have hp :=
                pow2Z_mul_le_z (rat_abs_nonneg _) (rat_abs_nonneg _)
                (by
                rw [rat_abs_of_nn hcn2j.2.1];
                exact hlj2Ub) (Rat.le_trans (hβ0Bd j0) T2.R.hNoOverflow.2.2.1)
                (by omega : (223 : Int) + 100 ≤ 323)
              rw [← rat_abs_mul] at hp
              have ht :=
                rat_abs_add_le
                (f64ValRat (f64Mul (sb.cn2Ws.getD j0.val 0#64) (sb.betaWs.getD j0.val 0#64)) -
                f64ValRat (sb.cn2Ws.getD j0.val 0#64) *
                f64ValRat (sb.betaWs.getD j0.val 0#64)) (f64ValRat (sb.cn2Ws.getD j0.val 0#64) *
                f64ValRat (sb.betaWs.getD j0.val 0#64))
              have hu := Rat.mul_le_mul_of_nonneg_right (by
                have := u64_le_half_z;
                grind : u64 ≤
                1) (rat_abs_nonneg (f64ValRat (sb.cn2Ws.getD j0.val 0#64) *
                f64ValRat (sb.betaWs.getD j0.val 0#64)))
              have he : eta64 ≤ pow2Z 323 := by unfold eta64; exact pow2Z_le_of_le (by omega)
              have h325 : pow2Z 325 = 4 * pow2Z 323 := by
                rw [show (325 : Int) = ((2 : Nat) : Int) + 323 by omega, pow2Z_add, pow2Z_nat_eq 2];
                rfl
              have := pow2Z_pos 323
              exact Rat.le_trans (by
                grind : (f64ValRat _).abs ≤
                pow2Z 325) (pow2Z_le_of_le (by omega))
            have ht :=
              rat_abs_add_le (f64ValRat dotVal)
              (f64ValRat (f64Mul (sb.cn2Ws.getD j0.val 0#64) (sb.betaWs.getD j0.val 0#64)))
            exact Rat.le_trans ht (pow2Z_sum_le_z hdAbs hb2Abs (k := 900) (c :=
              950) (by omega) (by omega) (by omega))
          have hcJEq := floatResultRel_eq_pack_of_res_not_nan hcJRel hcJNO.1
          have hlpNO := fadd_nearestOrOverflow hC0.1 hgwF
          have hlpF : f64IsFinite (f64Add (pb.lpWs.getD j0.val 0#64) gw) = true := by
            refine f64IsFinite_of_nearestOrOverflow_lt hlpNO.2 (pow2Z_le_lt_maxFinP_1000 (e :=
              950) ?_ (by omega))
            rw [hC0.2.1, hgwV, rat_abs_of_nn (Rat.add_nonneg (P.hlamPos j0) (Rat.le_of_lt hgwPos))]
            exact Rat.le_trans
              (pow2Z_sum_le_z (Rat.le_trans (T2.R.hlam j0).1 T2.R.hNoOverflow.2.2.2.1)
              (Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1) (k := 100) (c :=
              101) (by omega) (by omega) (by omega)) (pow2Z_le_of_le (by omega))
          have hlnNO := fadd_nearestOrOverflow hC0.2.2.1 hgwF
          have hlnF : f64IsFinite (f64Add (pb.lnWs.getD j0.val 0#64) gw) = true := by
            refine f64IsFinite_of_nearestOrOverflow_lt hlnNO.2 (pow2Z_le_lt_maxFinP_1000 (e :=
              950) ?_ (by omega))
            rw [hC0.2.2.2.1, hgwV,
              rat_abs_of_nn (Rat.add_nonneg (P.hlamNeg j0) (Rat.le_of_lt hgwPos))]
            exact Rat.le_trans
              (pow2Z_sum_le_z (Rat.le_trans (T2.R.hlam j0).2 T2.R.hNoOverflow.2.2.2.1)
              (Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1) (k := 100) (c :=
              101) (by omega) (by omega) (by omega)) (pow2Z_le_of_le (by omega))
          have hlpEq := floatResultRel_eq_pack_of_res_not_nan hlpRel hlpNO.1
          have hlnEq := floatResultRel_eq_pack_of_res_not_nan hlnRel hlnNO.1
          have haJNO := fadd_nearestOrOverflow hlj2F hC0.2.2.2.2.1
          have haJF : f64IsFinite (f64Add (sb.cn2Ws.getD j0.val 0#64) (pb.rhoWs.getD j0.val 0#64)) =
            true := by
            refine f64IsFinite_of_nearestOrOverflow_lt haJNO.2 (pow2Z_le_lt_maxFinP_1000 (e :=
              950) ?_ (by omega))
            rw [rat_abs_of_nn (Rat.add_nonneg hcn2j.2.1 (hC0.2.2.2.2.2.1.symm ▸ P.hrho j0))]
            exact Rat.le_trans (pow2Z_sum_le_z hlj2Ub (by
              rw [hC0.2.2.2.2.2.1];
              exact Rat.le_trans (T2.R.hrhoHi j0) T2.R.hNoOverflow.2.2.2.2.1) (k := 223) (c :=
              224) (by omega) (by omega) (by omega)) (pow2Z_le_of_le (by omega))
          have haJEq := floatResultRel_eq_pack_of_res_not_nan haJRel haJNO.1
          have haJPos : 0 <
            f64ValRat (f64Add (sb.cn2Ws.getD j0.val 0#64) (pb.rhoWs.getD j0.val 0#64)) := by
            have hrel := fadd_exact_subnormal_relErr hlj2F hC0.2.2.2.2.1 haJF
            rw [hC0.2.2.2.2.2.1, rat_abs_of_nn (Rat.add_nonneg hcn2j.2.1 (P.hrho j0)),
              rat_abs_le_iff] at hrel
            have hm := Rat.mul_le_mul_of_nonneg_right (by
              have := u64_le_half_z;
              grind : (1 / 2 : Rat) ≤ 1 - u64) (Rat.add_nonneg hcn2j.2.1 (P.hrho j0))
            have := T2.hρPos j0; grind
          have hcErr :=
            t2_coord_cJ_err T2.R j0 (by omega) hcn2 hβ0Fin hβ0Bd (hg0.symm ▸ hr0Drift) hdotF hdotErr
            hlj2bF hcJF
          have hlpErr : (f64ValRat (f64Add (pb.lpWs.getD j0.val 0#64) gw) -
            (P.lamPos j0 + P.gWeight gF)).abs ≤ u64 * (T2.R.M_lam + T2.R.M_w) + eta64 := by
            have hm := fadd_mixedRnErr hC0.1 hgwF hlpF; unfold MixedRnErr at hm
            rw [hC0.2.1, hgwV,
              rat_abs_of_nn (Rat.add_nonneg (P.hlamPos j0) (Rat.le_of_lt hgwPos))] at hm
            have h1 := Rat.mul_le_mul_of_nonneg_left (by
              have := (T2.R.hlam j0).1;
              have := T2.R.hgwHi gF;
              grind : P.lamPos j0 + P.gWeight gF ≤ T2.R.M_lam + T2.R.M_w) (Rat.le_of_lt u64_pos)
            grind
          have hlnErr : (f64ValRat (f64Add (pb.lnWs.getD j0.val 0#64) gw) -
            (P.lamNeg j0 + P.gWeight gF)).abs ≤ u64 * (T2.R.M_lam + T2.R.M_w) + eta64 := by
            have hm := fadd_mixedRnErr hC0.2.2.1 hgwF hlnF; unfold MixedRnErr at hm
            rw [hC0.2.2.2.1, hgwV,
              rat_abs_of_nn (Rat.add_nonneg (P.hlamNeg j0) (Rat.le_of_lt hgwPos))] at hm
            have h1 := Rat.mul_le_mul_of_nonneg_left (by
              have := (T2.R.hlam j0).2;
              have := T2.R.hgwHi gF;
              grind : P.lamNeg j0 + P.gWeight gF ≤ T2.R.M_lam + T2.R.M_w) (Rat.le_of_lt u64_pos)
            grind
          have ⟨hNew0, hcLeLp, hNegLnLeC, hSoftSing⟩ :=
            t2_sgl_inactive_singleton_prox_eq_zero T2 gF hKind hgwPos hs0 hsz1 j0 hg0 hβNear
            hIdentFp
            (aJ := f64Add (sb.cn2Ws.getD j0.val 0#64) (pb.rhoWs.getD j0.val 0#64))
            hcJF hlpF hlnF hC0.2.2.2.2.2.2.1 hC0.2.2.2.2.2.2.2 hcErr hlpErr hlnErr
          have hZeroBox0 : T2.loVal j0 ≤ 0 ∧ 0 ≤ T2.hiVal j0 :=
            (t2_sgl_inactive_snorm_le_gw T2 gF hKind hgwPos hs0 (Lg :=
              0) Rat.le_refl (Rat.le_of_lt T2.R.hLmaxPos)
              hβNear hIdentFp).1 j0 (by dsimp only [j0]; omega) (by dsimp only [j0]; omega)
          have hGoodSing : ProxInputsOptGood cJ aJ lpEff lnEff (pb.loWs.getD j0.val 0#64)
            (pb.hiWs.getD j0.val 0#64) :=
            ⟨hcJEq.symm ▸ hcJF, haJEq.symm ▸ haJF, haJEq.symm ▸ haJPos, hlpEq.symm ▸ hlpF,
              hlnEq.symm ▸ hlnF,
              not_iv_is_nan_of_lo hC0.2.2.2.2.2.2.1, not_iv_is_nan_of_hi hC0.2.2.2.2.2.2.2,
              fun hgt => False.elim (by rw [hcJEq, hlpEq] at hgt; grind),
              fun hlt => False.elim (by rw [hcJEq, hlnEq] at hlt; grind)⟩
          refine wp_join_same_eb (ts := [f64]) (fun (nb, ()) => nb = 0#64)
            (fun Jprox hJprox => by
              clear hG0 hm0; rw [hloG, hhiG]
              exact sglZ_sing_prox_wp hGoodSing (by
                rw [hcJEq, haJEq, hlpEq, hlnEq, hNew0];
                exact hJprox (0#64, ()) rfl))
            (fun _ (nb, ()) hnb => ?_)
          peel_blocks; subst hnb
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i hdiffRel; revert r hdiffRel; intro diff hdiffRel; rw [hbG] at hdiffRel
              have hr0DriftJ0 : ∀ i : Fin P.n,
                  (f64ValRat (sb.rWs.getD i.val 0#64) - P.res (fun c =>
                    f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤
                    tier2DriftBound T2.R j0.val := fun i => by
                have h := hr0Drift i; have hje : j0.val = P.g0 ⟨g.toNat, hg⟩ := hg0; rwa [hje]
              have hAxpyStep := tier2_axpy_drift_step T2.R j0 hβ0Bd (hβ0Fin j0) rfl f64IsFinite_zero
                (by
                  rw [f64ValRat_zero, show (0 : Rat).abs = 0 by decide];
                  exact T2.R.hMβ) hr0Fin hr0DriftJ0 (fun i => hColX i j0)
              have hdiffEq : diff = f64Sub 0#64 (sb.betaWs.getD j0.val 0#64) :=
                floatResultRel_eq_pack_of_res_not_nan hdiffRel hAxpyStep.1
              have hdiffF : f64IsFinite diff = true := hdiffEq.symm ▸ hAxpyStep.2.1
              have hSingLg : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ P.colSq j0 := by
                unfold rangeSum; rw [← finSum_ite_eq j0 (P.colSq j0)]
                exact finSum_le fun k => by
                  by_cases hk : k = j0
                  · subst hk;
                      simp only [show P.g0 gF ≤ j0.val ∧ j0.val < P.g1 gF by
                      dsimp only [j0];
                      omega, ↓reduceIte]; exact Rat.le_refl
                  · have hne : k.val ≠ j0.val := fun h => hk (Fin.ext h)
                    simp only [hk,
                      show ¬(P.g0 gF ≤ k.val ∧ k.val < P.g1 gF) by
                      dsimp only [j0] at hne;
                      omega, ↓reduceIte]; exact Rat.le_refl
              have hDesc := t2_sgl_inactive_zero_descent P gF hSingLg hKind hgwPos hs0NB hSoftSing
              have hBoxNext : P.BoxFeas (setCoord (fun c =>
                f64ValRat (sb.betaWs.getD c.val 0#64)) j0 0) := fun c => by
                unfold setCoord; by_cases hc : c = j0
                · subst hc; simp only [↓reduceIte]; rw [T2.hlo j0, T2.hhi j0]; exact hZeroBox0
                · simp only [hc, ↓reduceIte]; exact hBox0 c
              refine wp_join0
                (fun ml' => ∃ b' r' : List (BitVec 64), b'.length = P.p ∧ r'.length = P.n ∧
                  SglZMem probPtr stPtr ps pb st sb b' r' sb.betaTmpWs R ml' ∧
                  let β' : RVec P.p := fun c => f64ValRat (b'.getD c.val 0#64)
                  (∀ c : Fin P.p,
                    ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
                    b'.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
                  (∀ c : Fin P.p, f64IsFinite (b'.getD c.val 0#64) = true) ∧ P.BoxFeas β' ∧
                  (∀ i : Fin P.n, f64IsFinite (r'.getD i.val 0#64) = true) ∧
                  (∀ i : Fin P.n,
                    (f64ValRat (r'.getD i.val 0#64) - P.res β' i).abs ≤
                    tier2DriftBound T2.R (P.g1 gF)) ∧
                  (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = 0) ∧
                  (∃ s' : Fin P.effNg → Rat, P.NormBounds β' s' ∧ (∀ g',
                    g' ≠ gF → s' g' = sInit g') ∧
                    P.unifiedObj β' s' ≤ P.unifiedObj (fun c =>
                      f64ValRat (sb.betaWs.getD c.val 0#64)) sInit))
                (fun _ ml' ⟨b', r', hb', hr', hm', h1, h2, h3, h4, h5, h6, h7⟩ => by
                  sym =>
                    fsteps;
                    tactic =>
                      exact hQBox.unbox _ b' r' sb.betaTmpWs ml' hb' hr' hbtL hm' h1 h2 h3 h4 h5 h6
                        h7)
                (fun J0 hJ0 => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hdT : fcmpLeaf .ne .d diff 0#64 = true := by assumption
                    have hdiffNZ : f64ValRat diff ≠ 0 := fun h0 => by
                      have hc := (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mp hdT;
                        rw [f64ValRat_zero] at hc; exact hc h0
                    rename_i m1 pk _ hpk hm1; clear_value m1
                    have hpkEq : pk = sb.betaWs.set j0.val 0#64 := by assumption
                    have hpreL : (sb.betaTmpWs.take g0.toNat).length = g0.toNat :=
                      List.length_take_of_le (by omega)
                    have hm1S : SglZMem probPtr stPtr ps pb st sb pk sb.rWs
                      (sb.betaTmpWs.take g0.toNat ++ sb.betaTmpWs.drop g0.toNat) R m1 :=
                      sglZ_of_grad g0 (sep_cast hm1 (by sep_perm)) hpreL hg0Le (by omega)
                    rw [List.take_append_drop] at hm1S
                    refine axpy_sglZ_wp hAxpy rfl hm1S hVal hg0p hrL fun r' m2 hr' hm2 hFma => ?_
                    sym =>
                      fsteps
                      tactic =>
                        have hβ'Eq : (fun c : Fin P.p => f64ValRat (pk.getD c.val 0#64)) =
                            P.setBlock gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) (fun _ =>
                              0) := by
                          funext c; rw [hpkEq]; unfold UnifiedProb.setBlock; by_cases hc : c = j0
                          · subst hc; split
                            · rw [getD_set_self sb.betaWs j0.val 0#64 0#64 (by omega),
                                f64ValRat_zero]
                            · exfalso; dsimp only [j0] at *; omega
                          · have hne : c.val ≠ j0.val := fun h => hc (Fin.ext h)
                            split
                            · exfalso; dsimp only [j0] at hne; omega
                            · rw [getD_set_ne sb.betaWs j0.val c.val 0#64 0#64 hne]
                        have hSetEq : P.setBlock gF (fun c =>
                          f64ValRat (sb.betaWs.getD c.val 0#64)) (fun _ => 0) =
                            setCoord (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) j0 0 := by
                          funext c; unfold UnifiedProb.setBlock setCoord; by_cases hc : c = j0
                          · subst hc;
                              simp [show P.g0 gF ≤ j0.val ∧ j0.val < P.g1 gF by
                              dsimp only [j0];
                              omega]
                          · have hne : c.val ≠ j0.val := fun h => hc (Fin.ext h)
                            simp [hc,
                              show ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) by
                              dsimp only [j0] at hne;
                              omega]
                        have hr'All : ∀ i : Fin P.n, f64IsFinite (r'.getD i.val 0#64) = true ∧
                            (f64ValRat (r'.getD i.val 0#64) - P.res (fun c =>
                              f64ValRat (pk.getD c.val 0#64)) i).abs ≤
                              tier2DriftBound T2.R (P.g1 gF) := by
                          intro i; have hfma := hFma i (by
                            dsimp only [Arg.val];
                            rwa [f64IsFinite_fneg]) (hr0Fin i)
                          have hd := hAxpyStep.2.2.2 i; rw [← hdiffEq, f64ValRat_zero] at hd
                          simp only [hdiffNZ, ↓reduceIte] at hd
                          rw [hβ'Eq, hSetEq, hfma, show P.g1 gF = j0.val + 1 by
                            dsimp only [j0];
                            omega]; exact hd
                        refine ⟨pk, r', by omega, hr', hm2, ?_, ?_,
                          hβ'Eq.symm ▸ hSetEq.symm ▸ hBoxNext,
                          fun i => (hr'All i).1, fun i => (hr'All i).2, ?_,
                          ⟨P.setNorm sInit gF 0, hβ'Eq.symm ▸ hDesc.1, hDesc.2.1,
                            hβ'Eq.symm ▸ hDesc.2.2⟩⟩
                        · intro c hc;
                            rw [hpkEq,
                            getD_set_ne sb.betaWs j0.val c.val 0#64 0#64 (by
                            dsimp only [j0];
                            omega)]
                        · intro c; rw [hpkEq]; by_cases hcj : c.val = j0.val
                          · rw [hcj, getD_set_self sb.betaWs j0.val 0#64 0#64 (by omega)];
                              exact f64IsFinite_zero
                          · rw [getD_set_ne sb.betaWs j0.val c.val 0#64 0#64 hcj]; exact hβ0Fin c
                        · intro j hj0 hj1
                          change (fun c : Fin P.p => f64ValRat (pk.getD c.val 0#64)) j = 0
                          rw [hβ'Eq]; unfold UnifiedProb.setBlock; simp [hj0, hj1]
                · tactic =>
                    have hdF : fcmpLeaf .ne .d diff 0#64 = false := by assumption
                    have hdiffZ : f64ValRat diff = 0 := by
                      by_cases hz : f64ValRat diff = 0; exact hz
                      exfalso;
                        have hc :=
                        (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mpr (by
                        rw [f64ValRat_zero];
                        exact hz)
                      rw [hc] at hdF; cases hdF
                    have holdZ : f64ValRat (sb.betaWs.getD j0.val 0#64) = 0 := by
                      have h := hAxpyStep.2.2.1.mp (hdiffEq ▸ hdiffZ); rw [f64ValRat_zero] at h;
                        exact h.symm
                    have hβ'Eq : (fun c : Fin P.p => f64ValRat (sb.betaWs.getD c.val 0#64)) =
                      setCoord (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) j0 0 := by
                      funext c; unfold setCoord; by_cases hc : c = j0
                      · rw [hc]; simp only [↓reduceIte]; exact holdZ
                      · simp only [hc, ↓reduceIte]
                    have hr'D : ∀ i : Fin P.n, (f64ValRat (sb.rWs.getD i.val 0#64) - P.res (fun c =>
                      f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤
                      tier2DriftBound T2.R (P.g1 gF) := by
                      intro i; have hd := hAxpyStep.2.2.2 i; rw [← hdiffEq, f64ValRat_zero] at hd
                      simp only [hdiffZ, ↓reduceIte] at hd;
                        rw [hβ'Eq, show P.g1 gF = j0.val + 1 by dsimp only [j0]; omega]; exact hd.2
                    refine ⟨sb.betaWs, sb.rWs, hbL, hrL, hm0, fun _ _ =>
                      rfl, hβ0Fin, hBox0, hr0Fin, hr'D, ?_,
                      ⟨sInit, hs0NB, fun _ _ => rfl, Rat.le_refl⟩⟩
                    intro j hj0 hj1; have hje : j = j0 := Fin.ext (by dsimp only [j0]; omega);
                      rw [hje]; exact holdZ

/-- **Tier-2 Inactive `GROUP_SGL` (`T2.sStar gF = 0`) Exact-Zero WP (`<= std3`, zero
`maxHeartbeats`).** -/
public theorem bwen_vsolv_update_group_sgl_zero_wp (Γ : Env)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec) :
    ∀ xs m Q X, bwenVsolvUpdateGroupSglZeroSpec xs m Q X →
      Func.wp Γ bwen_vsolv_update_group_sgl_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, st, sb, R, hg, sInit, hm, hVal, hWf,
      hKind, hgwPos, hs0, hcn2, hgfrob, hβ0Fin, hBox0, hs0NB, hr0Fin, hr0Drift, hObj0, hIdentFp, hQ⟩
  unfold Func.wp bwen_vsolv_update_group_sgl_body; dsimp only
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPp := hVal.2.1; have hPng := hVal.2.2.1; have hngPos := T2.hngPos
  have hngNe : ps.nGroups ≠ 0#64 := fun h => by
    have h0 : ps.nGroups.toNat = 0 := (by rw [h]; rfl);
    omega
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hQBox : BoxP _ := ⟨fun md b' r' bt' ml hb' hr' hbt' hm' h1 h2 h3 h4 h5 h6 h7 =>
    hQ md { sb with betaWs := b', rWs := r', betaTmpWs := bt' } ml rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨hb', hthL, hscL, hcn2L, hcnhL, hgfL, hr', hw2nL, hbpL, hbt', hrtL⟩ hm' h1 h2 h3 h4 h5 h6 h7⟩
  clear hQ
  have hβ0Bd : ∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ T2.R.M_β := fun c => by
    have ⟨hloC, hhiC⟩ := hBox0 c; rw [T2.hlo c] at hloC; rw [T2.hhi c] at hhiC
    unfold loSat at hloC; unfold hiSat at hhiC
    have ⟨hbLo, hbHi⟩ := T2.hboxBd c
    rw [rat_abs_le_iff] at hbLo hbHi ⊢; exact ⟨by grind, by grind⟩
  have hβNear := t2_near_of_obj_le_ident T2 hBox0 hs0NB hObj0
  have hm0 : SglZMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem := hm
  have hHdr0 := sglZ_view_hdr hm0; simp only [hngNe, ↓reduceIte] at hHdr0; clear hm
  have hLens := valid_grp_lens hVal hg hngNe
  have hGpos := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hngPos).2 gF
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
        (fun _ _ => by
          sym =>
          fsteps_nogrp;
          tactic =>
          rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat) (j :=
          g.toNat) (by omega) rfl]; exact hLens.2.2.2.2.2.2.1)
        (fun _ (g0, ()) hg0 => ?_)
      peel_blocks; dsimp only at hg0
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
        (fun _ _ => by
          have hg1N : (g + 1).toNat = g.toNat + 1 := hLens.2.2.2.2.2.1
          sym =>
            fsteps_nogrp;
            tactic =>
            rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat + 1) (j :=
            g.toNat + 1) (by omega) rfl]; exact hLens.2.2.2.2.2.2.2)
        (fun _ (g1, ()) hg1 => ?_)
      peel_blocks; dsimp only at hg1
      refine wp_join_same_eb (ts := [f64]) (fun xs =>
        f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
        (fun _ _ => by
          sym =>
          fsteps_nogrp;
          tactic =>
          rw [getElem_eq_getD pb.gWws 0#64 (i := g.toNat) (j := g.toNat) (by omega) rfl];
          exact hGpos.2)
        (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
      peel_blocks; dsimp only at hgwF hgwV
      have hgwNe0 : fcmpLeaf .eq .d gw 0#64 = false := by
        by_cases ht : fcmpLeaf .eq .d gw 0#64 = true
        · exfalso; have h := (fcmpLeaf_eq_rat_eq hgwF f64IsFinite_zero).mp ht;
            rw [hgwV, f64ValRat_zero] at h; grind
        · cases h : fcmpLeaf .eq .d gw 0#64; rfl; exact absurd h ht
      clear hHdr0
      sym =>
        fsteps_nogrp
        · -- Fast path 2: singleton `g1 - g0 == 1#64`
          ftactic =>
            have hsub1 : (g1 - g0) = 1#64 := by assumption
            have hsz1 : P.g1 gF - P.g0 gF = 1 := by
              have h := BitVec.toNat_sub_of_le (show g0.toNat ≤ g1.toNat by omega)
              rw [hsub1] at h; change 1 = g1.toNat - g0.toNat at h; omega
            exact sglZ_singleton_wp T2 hDot hAxpy hVal hbL hrL hbtL hcn2L hg0 hg1 hKind hgwPos hgwF
              hgwV
              hs0 hcn2 hβ0Fin hβ0Bd hBox0 hs0NB hr0Fin hr0Drift hβNear hIdentFp hsz1 hm0 hQBox
        · -- Main path: `2 ≤ g1 - g0`
          ftactic =>
            have hsubNe : (g1 - g0) ≠ 1#64 := by assumption
            have hsz2 : 2 ≤ P.g1 gF - P.g0 gF := by
              by_cases h1 : g1.toNat - g0.toNat = 1
              · exfalso; have h := BitVec.toNat_sub_of_le (show g0.toNat ≤ g1.toNat by omega)
                exact hsubNe (BitVec.eq_of_toNat_eq (by rw [h, h1]; rfl))
              · omega
            exact sglZ_main_wp T2 hDot hAxpy hVal hbL hrL hbtL hgfL hg0 hg1 hKind hgwPos hgwF hgwV
              hs0 hgfrob hβ0Fin hβ0Bd hBox0 hs0NB hr0Fin hr0Drift hβNear hIdentFp hsz2 hm0 hQBox


#assert_std3 bwen_vsolv_update_group_sgl_zero_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2SglIdentWp
