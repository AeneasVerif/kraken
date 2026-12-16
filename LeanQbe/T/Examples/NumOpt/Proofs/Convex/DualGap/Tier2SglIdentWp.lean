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
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2SglIdentWp`: Inactive `GROUP_SGL` & Full-Cycle Identification WP

Verifies (`<= std3`, zero `maxHeartbeats` overrides):
1. `bwen_vsolv_update_group_sgl_zero_wp` (`bwenVsolvUpdateGroupSglZeroSpec`): when `T2.sStar gF =
   0`, both singleton (`g1 - g0 = 1`) and multi-coordinate (`g1 - g0 ≥ 2`) `GROUP_SGL` updates set
   every coordinate in `[g0, g1)` to exact `0.0` (with zero bisection!) and achieve exact monotone
   descent `P.unifiedObj β' s' ≤ P.unifiedObj β0 sInit`.
-/

set_option autoImplicit false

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

/-! ## 1. C0 Subexpressions, Direct SglMem Wrappers & Pure Helper Lemmas -/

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

private structure BoxP (P : Prop) : Prop where
  unbox : P

private theorem rat_add_le_right {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem rat_add_le_left {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_right c h1) (rat_add_le_left b h2)

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem rat_neg_nonpos {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_addr_off_sub (base g0 j : BitVec 64) :
    base + g0 * 8#64 + (j - g0) * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) := by
  have hsub : g0 + (j - g0) = j := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [BitVec.add_assoc, ← BitVec.add_mul, hsub, bv64_addr_idx]

private theorem store_array64_f64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) :=
  store_array64 v hi h

private theorem sglMem_view {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} :
    SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
          st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
          st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
          st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
        array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R) m := by
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords
    VsolvStateMem BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords
  dsimp only [List.cons_append, List.nil_append]
  exact ⟨fun h => fperm% h, fun h => fperm% h⟩

private theorem wp_sgl_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_st {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hv : ([st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
      st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
      st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
      st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] :
        List (BitVec 64))[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 rfl hi) (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pBeta + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx st.pBeta j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_st_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pBeta + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : ∀ m', SglMem probPtr stPtr ps pb st sb (betaWs.set j.toNat v.val) rWs betaTmpWs R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx st.pBeta j)
  let ⟨hok, hst⟩ := store_array64_f64 (a := st.pBeta) v.val hj (fperm% (sglMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (sglMem_view.mpr (fperm% (haddr ▸ hst)))⟩

private theorem wp_sgl_ld_cn2 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pColNorm2 + j * 8#64) (hj : j.toNat < sb.cn2Ws.length)
    (hk : wp Γ Q X (k (sb.cn2Ws[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨sb.cn2Ws[j.toNat]'hj,
    (ha.trans (bv64_addr_idx st.pColNorm2 j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_gfrob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (g : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pGrpFrob + g * 8#64) (hg : g.toNat < sb.gfrobWs.length)
    (hk : wp Γ Q X (k (sb.gfrobWs[g.toNat]'hg)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨sb.gfrobWs[g.toNat]'hg,
    (ha.trans (bv64_addr_idx st.pGrpFrob g)) ▸ loadVal_array64 hg (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_st_betaTmp_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (g0 j : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pBetaTmp + g0 * 8#64 + (j - g0) * 8#64) (hj : j.toNat < betaTmpWs.length)
    (hk : ∀ m', SglMem probPtr stPtr ps pb st sb betaWs rWs (betaTmpWs.set j.toNat v.val) R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_off_sub st.pBetaTmp g0 j)
  let ⟨hok, hst⟩ := store_array64_f64 (a := st.pBetaTmp) v.val hj (fperm% (sglMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (sglMem_view.mpr (fperm% (haddr ▸ hst)))⟩

private theorem wp_sgl_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamPos j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamNeg j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pRho + j * 8#64) (hj : j.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.rhoWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pRho j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pLo + j * 8#64) (hj : j.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.loWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLo j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pHi + j * 8#64) (hj : j.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.hiWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pHi j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

private theorem eq_of_le_of_not_ult {j g1 : BitVec 64}
    (hjLe : j.toNat ≤ g1.toNat) (hF : decide (j.toNat < g1.toNat) = false) :
    j.toNat = g1.toNat :=
  Nat.le_antisymm hjLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hF))

private theorem decodeLo_some_some {w : BitVec 64} {r : Rat}
    (h : decodeLoBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · have hff : f64IsFinite w = false := Bool.eq_false_iff.mpr hf
    by_cases hi : (w == 0xFFF0000000000000#64) = true <;>
      simp only [hff, hi, Bool.false_eq_true, ↓reduceIte] at h <;> cases h

private theorem decodeHi_some_some {w : BitVec 64} {r : Rat}
    (h : decodeHiBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · have hff : f64IsFinite w = false := Bool.eq_false_iff.mpr hf
    by_cases hi : (w == 0x7FF0000000000000#64) = true <;>
      simp only [hff, hi, Bool.false_eq_true, ↓reduceIte] at h <;> cases h

private theorem boxFeas_abs_le_Mβ {P : UnifiedProb} (T2 : Tier2DualGapRegime P) {β : RVec P.p}
    (hBox : P.BoxFeas β) (c : Fin P.p) : (β c).abs ≤ T2.R.M_β := by
  have ⟨hloC, hhiC⟩ := hBox c; rw [T2.hlo c] at hloC; rw [T2.hhi c] at hhiC
  unfold loSat at hloC; unfold hiSat at hhiC
  have ⟨hbLo, hbHi⟩ := T2.hboxBd c
  rw [rat_abs_le_iff] at hbLo hbHi ⊢
  exact ⟨Rat.le_trans hbLo.1 hloC, Rat.le_trans hhiC hbHi.2⟩

private theorem sglZ_ratPow_le_16pu {p k : Nat} (hk : k ≤ p + 1) (hp : p ≤ bwenMaxDim) :
    ratPow (1 + u64) k ≤ 1 + 16 * ((p : Rat) + 1) * u64 := by
  have hp20 : (p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z hp
  have hp1 : (p : Rat) + 1 ≤ pow2Z 21 := by
    have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
    have hsum := rat_add_le_add hp20 h1
    rw [show pow2Z 20 + pow2Z 20 = pow2Z 21 by
      rw [show (21 : Int) = 20 + 1 from rfl, pow2Z_add_one 20,
        show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1, Rat.add_mul, Rat.one_mul]] at hsum
    exact hsum
  have hp1NN : (0 : Rat) ≤ (p : Rat) + 1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have huNN : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have hpu : 16 * ((p : Rat) + 1) * u64 ≤ 1 := by
    have h16 : 16 * ((p : Rat) + 1) ≤ pow2Z 25 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hp1 (by decide : (0 : Rat) ≤ 16)
      have h25 : (16 : Rat) * pow2Z 21 = pow2Z 25 := by
        rw [show (25 : Int) = ((4 : Nat) : Int) + 21 from rfl, pow2Z_add, pow2Z_nat_eq 4]; rfl
      rwa [h25] at hm
    have hm := pow2Z_mul_le_z (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) hp1NN)
      huNN h16 u64_le_pow2Z_z (by decide : (25 : Int) + (-53) ≤ 0)
    rwa [pow2Z_zero] at hm
  have aux : ∀ m, m ≤ p + 1 → ratPow (1 + u64) m ≤ 1 + 2 * (m : Rat) * u64 := by
    intro m hm; induction m with
    | zero =>
      unfold ratPow
      rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
      exact Rat.le_refl
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := Rat.natCast_add _ _
      have hmLe : (m : Rat) ≤ (p : Rat) + 1 := by
        have h1 := Rat.natCast_le_natCast.mpr (Nat.le_of_succ_le hm)
        rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h1
      have h2mu : 2 * (m : Rat) * u64 ≤ 1 := by
        have h1 := Rat.mul_le_mul_of_nonneg_right hmLe huNN
        have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 2)
        have h3 := Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 16)
          (Rat.mul_nonneg hp1NN huNN)
        rw [← Rat.mul_assoc, ← Rat.mul_assoc] at h2 h3
        exact Rat.le_trans h2 (Rat.le_trans h3 hpu)
      have hm1 := Rat.mul_le_mul_of_nonneg_left hprev
        (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) huNN)
      have hm2 := Rat.mul_le_mul_of_nonneg_right h2mu huNN
      unfold ratPow; rw [hcast]
      have hExp : (1 + u64) * (1 + 2 * (m : Rat) * u64) =
          1 + (2 * (m : Rat) * u64 + u64) + 2 * (m : Rat) * u64 * u64 := by
        rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one,
          Rat.mul_comm u64 (2 * (m : Rat) * u64),
          ← Rat.add_assoc (1 + 2 * (m : Rat) * u64) u64 (2 * (m : Rat) * u64 * u64),
          Rat.add_assoc 1 (2 * (m : Rat) * u64) u64]
      have hStep := Rat.le_trans hm1 (hExp ▸ rat_add_le_left _ hm2)
      have hRhs : 1 + (2 * (m : Rat) * u64 + u64) + 1 * u64 = 1 + 2 * ((m : Rat) + 1) * u64 := by
        rw [Rat.one_mul, Rat.add_assoc 1, Rat.add_assoc (2 * (m : Rat) * u64) u64 u64,
          show u64 + u64 = 2 * u64 by
            rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1, Rat.add_mul, Rat.one_mul],
          Rat.mul_add 2 (m : Rat) 1, Rat.mul_one, Rat.add_mul (2 * (m : Rat)) 2 u64]
      rwa [hRhs] at hStep
  have h1 := aux k hk
  have hkLe : (k : Rat) ≤ (p : Rat) + 1 := by
    have h := Rat.natCast_le_natCast.mpr hk
    rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hkLe huNN)
    (by decide : (0 : Rat) ≤ 2)
  have h3 := Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 16)
    (Rat.mul_nonneg hp1NN huNN)
  rw [← Rat.mul_assoc, ← Rat.mul_assoc] at h2 h3
  exact Rat.le_trans h1 (rat_add_le_left 1 (Rat.le_trans h2 h3))

private theorem sglZ_sing_prox_inputs {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {ps : BwenProbStruct} {pb : ProbBufs} {sb : VsolvBufs}
    {gF : Fin P.effNg} {j0 : Fin P.p} {gw dotVal aJ lj2b cJ lpEff lnEff : BitVec 64}
    (hVal : ValidatedProb ps pb P) (hKind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hs0 : T2.sStar gF = 0) (hsz1 : P.g1 gF - P.g0 gF = 1) (hj0Eq : j0.val = P.g0 gF)
    (hcn2 : ColNorm2Tier2Ok P sb.cn2Ws)
    (hβ0Fin : ∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true)
    (hβ0Bd : ∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ T2.R.M_β)
    (hr0Drift : ∀ i : Fin P.n,
      (f64ValRat (sb.rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound T2.R (P.g0 gF))
    (hβNear : normSq (vecSub (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hdotPre : 2 * finSum (fun i : Fin P.n =>
        (P.X i j0 * f64ValRat (sb.rWs.getD i.val 0#64)).abs) +
      2 * (P.n : Rat) * eta64 < pow2Z 900)
    (hdotF : f64IsFinite dotVal = true)
    (hdotErr : (f64ValRat dotVal -
      dot (P.col j0) (fun i => f64ValRat (sb.rWs.getD i.val 0#64))).abs ≤
      2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
        (P.X i j0 * f64ValRat (sb.rWs.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64)
    (haJRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (sb.cn2Ws.getD j0.val 0#64)) (unpackFloat .d (pb.rhoWs.getD j0.val 0#64))) aJ)
    (hlj2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (sb.cn2Ws.getD j0.val 0#64))
      (unpackFloat .d (sb.betaWs.getD j0.val 0#64))) lj2b)
    (hcJRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d dotVal) (unpackFloat .d lj2b)) cJ)
    (hlpRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (pb.lpWs.getD j0.val 0#64)) (unpackFloat .d gw)) lpEff)
    (hlnRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (pb.lnWs.getD j0.val 0#64)) (unpackFloat .d gw)) lnEff) :
    ProxInputsOptGoodOrInf cJ aJ lpEff lnEff (pb.loWs.getD j0.val 0#64) (pb.hiWs.getD j0.val 0#64) ∧
    vsolvScalarProxStep cJ aJ lpEff lnEff (pb.loWs.getD j0.val 0#64) (pb.hiWs.getD j0.val 0#64) =
      0#64 ∧
    (T2.loVal j0 ≤ 0 ∧ 0 ≤ T2.hiVal j0) ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j)
      (P.colSq j0 * f64ValRat (sb.betaWs.getD j.val 0#64) +
        P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) j))) ≤ ratSq (P.gWeight gF) := by
  have hC0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j0
  have hcn2j := hcn2.2 j0; have hlj2F := hcn2j.1
  have hcolLe : P.colSq j0 ≤ (P.n : Rat) * ratSq T2.R.M_X := by
    unfold UnifiedProb.colSq normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le
      (by rw [rat_abs_of_nn T2.R.hMX]; exact T2.R.hX i j0)
  have hpow := tier2_pow2_bounds T2.R
  have hlj2Ub : f64ValRat (sb.cn2Ws.getD j0.val 0#64) ≤ pow2Z 223 := by
    have h1 : P.colSq j0 ≤ T2.R.c_max := by
      unfold Tier2BlockRegime.c_max
      have hnn := Rat.add_nonneg T2.R.hMρ T2.R.hMw
      have h := rat_add_le_left ((P.n : Rat) * ratSq T2.R.M_X) hnn; rw [Rat.add_zero] at h
      exact Rat.le_trans hcolLe (Rat.add_assoc _ _ _ ▸ h)
    have h2 : 2 * (P.n : Rat) * u64 * P.colSq j0 + 2 * (P.n : Rat) * eta64 ≤ T2.R.δ_col := by
      unfold Tier2BlockRegime.δ_col
      have hA := Rat.mul_le_mul_of_nonneg_left hcolLe
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := P.n)))
          (Rat.le_of_lt u64_pos))
      have hEq : 2 * (P.n : Rat) * u64 * ((P.n : Rat) * ratSq T2.R.M_X) =
          2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq T2.R.M_X := by
        rw [← Rat.mul_assoc (2 * (P.n : Rat) * u64),
          Rat.mul_assoc (2 * (P.n : Rat)) u64 (P.n : Rat),
          Rat.mul_comm u64 (P.n : Rat), ← Rat.mul_assoc (2 * (P.n : Rat))]
      rw [hEq] at hA
      exact rat_add_le_right _ hA
    have hErr := (rat_abs_le_iff.mp hcn2j.2.2).2
    have hle : f64ValRat (sb.cn2Ws.getD j0.val 0#64) ≤ P.colSq j0 + T2.R.δ_col := by
      have h := rat_add_le_right (P.colSq j0) (Rat.le_trans hErr h2)
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm] at h
      exact h
    exact Rat.le_trans (Rat.le_trans hle (rat_add_le_right _ h1))
      (pow2Z_sum_le_z hpow.2.2.2.1 hpow.2.2.2.2.2.2.1 (k := 222) (c := 223)
        (by decide) (by decide) (by decide))
  have hlj2bNO := fmul_nearestOrOverflow hlj2F (hβ0Fin j0)
  have hlj2bF : f64IsFinite (f64Mul (sb.cn2Ws.getD j0.val 0#64)
      (sb.betaWs.getD j0.val 0#64)) = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlj2bNO.2
      (pow2Z_le_lt_maxFinP_1000 (e := 950) ?_ (by decide))
    rw [rat_abs_mul]
    have hm := pow2Z_mul_le_z (rat_abs_nonneg _) (rat_abs_nonneg _)
      (by rw [rat_abs_of_nn hcn2j.2.1]; exact hlj2Ub)
      (Rat.le_trans (hβ0Bd j0) T2.R.hNoOverflow.2.2.1) (by decide : (223 : Int) + 100 ≤ 323)
    exact Rat.le_trans hm (pow2Z_le_of_le (by decide))
  have hlj2bEq := floatResultRel_eq_pack_of_res_not_nan hlj2bRel hlj2bNO.1
  rw [hlj2bEq] at hcJRel
  have hcJNO := fadd_nearestOrOverflow hdotF hlj2bF
  have hcJF : f64IsFinite (f64Add dotVal (f64Mul (sb.cn2Ws.getD j0.val 0#64)
      (sb.betaWs.getD j0.val 0#64))) = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hcJNO.2
      (pow2Z_le_lt_maxFinP_1000 (e := 950) ?_ (by decide))
    have hdAbs : (f64ValRat dotVal).abs ≤ pow2Z 900 := by
      have h1 : (f64ValRat dotVal).abs ≤
          (f64ValRat dotVal - dot (P.col j0) (fun i => f64ValRat (sb.rWs.getD i.val 0#64))).abs +
          (dot (P.col j0) (fun i => f64ValRat (sb.rWs.getD i.val 0#64))).abs := by
        have h := rat_abs_add_le
          (f64ValRat dotVal - dot (P.col j0) (fun i => f64ValRat (sb.rWs.getD i.val 0#64)))
          (dot (P.col j0) (fun i => f64ValRat (sb.rWs.getD i.val 0#64)))
        have heq : f64ValRat dotVal - dot (P.col j0) (fun i => f64ValRat (sb.rWs.getD i.val 0#64)) +
            dot (P.col j0) (fun i => f64ValRat (sb.rWs.getD i.val 0#64)) = f64ValRat dotVal := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rwa [heq] at h
      have h2 := finSum_abs_le_l1 (fun i : Fin P.n => P.X i j0 * f64ValRat (sb.rWs.getD i.val 0#64))
      unfold l1Norm at h2; unfold dot UnifiedProb.col at h1 hdotErr
      have hnu : 2 * (P.n : Rat) * u64 ≤ 1 := by
        have h2n : 2 * (P.n : Rat) ≤ pow2Z 21 := by
          have h :=
            Rat.mul_le_mul_of_nonneg_left (dim_le_pow2Z20_z P.hn.2) (by decide : (0 : Rat) ≤ 2)
          rwa [← pow2Z_add_one 20] at h
        have hm := pow2Z_mul_le_z (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) Rat.natCast_nonneg)
          (Rat.le_of_lt u64_pos) h2n u64_le_pow2Z_z (by decide : (21 : Int) + (-53) ≤ 0)
        rwa [pow2Z_zero] at hm
      let S := finSum (fun i : Fin P.n => (P.X i j0 * f64ValRat (sb.rWs.getD i.val 0#64)).abs)
      have hm := Rat.mul_le_mul_of_nonneg_right hnu
        (finSum_nonneg (f := fun i : Fin P.n =>
          (P.X i j0 * f64ValRat (sb.rWs.getD i.val 0#64)).abs) fun _ => rat_abs_nonneg _)
      rw [Rat.one_mul] at hm
      have hSum :=
        Rat.le_trans h1 (rat_add_le_add (Rat.le_trans hdotErr (rat_add_le_right _ hm)) h2)
      have h2S : S + 2 * (P.n : Rat) * eta64 + S = 2 * S + 2 * (P.n : Rat) * eta64 := by
        rw [Rat.add_comm S (2 * (P.n : Rat) * eta64), Rat.add_assoc,
          Rat.add_comm (2 * (P.n : Rat) * eta64) (S + S),
          show S + S = 2 * S by
            rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1, Rat.add_mul, Rat.one_mul]]
      rw [h2S] at hSum
      exact Rat.le_trans hSum (Rat.le_of_lt hdotPre)
    have hb2Abs : (f64ValRat (f64Mul (sb.cn2Ws.getD j0.val 0#64)
        (sb.betaWs.getD j0.val 0#64))).abs ≤ pow2Z 400 := by
      have hm := fmul_mixedRnErr hlj2F (hβ0Fin j0) hlj2bF; unfold MixedRnErr at hm
      have hp := pow2Z_mul_le_z (rat_abs_nonneg _) (rat_abs_nonneg _)
        (by rw [rat_abs_of_nn hcn2j.2.1]; exact hlj2Ub)
        (Rat.le_trans (hβ0Bd j0) T2.R.hNoOverflow.2.2.1) (by decide : (223 : Int) + 100 ≤ 323)
      rw [← rat_abs_mul] at hp
      let P0 := f64ValRat (sb.cn2Ws.getD j0.val 0#64) * f64ValRat (sb.betaWs.getD j0.val 0#64)
      let M0 := f64ValRat (f64Mul (sb.cn2Ws.getD j0.val 0#64) (sb.betaWs.getD j0.val 0#64))
      have ht : M0.abs ≤ (M0 - P0).abs + P0.abs := by
        have h := rat_abs_add_le (M0 - P0) P0
        have heq : M0 - P0 + P0 = M0 := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rwa [heq] at h
      have hu1 : u64 ≤ 1 := Rat.le_trans u64_le_half_z
        (rat_div_le_div_of_nonneg_right (by decide : (1 : Rat) ≤ 2) (by decide : (0 : Rat) < 2)
          |> fun h => by rwa [Rat.div_def 2 2, Rat.mul_inv_cancel 2 (by decide)] at h)
      have hu := Rat.mul_le_mul_of_nonneg_right hu1 (rat_abs_nonneg P0)
      rw [Rat.one_mul] at hu
      have he : eta64 ≤ pow2Z 323 := by unfold eta64; exact pow2Z_le_of_le (by decide)
      have h325 : pow2Z 325 = 4 * pow2Z 323 := by
        rw [show (325 : Int) = ((2 : Nat) : Int) + 323 from rfl, pow2Z_add, pow2Z_nat_eq 2]; rfl
      have h3 : P0.abs + eta64 + P0.abs ≤ 4 * pow2Z 323 := by
        have h1 := rat_add_le_add (rat_add_le_add hp he) hp
        have h34 : pow2Z 323 + pow2Z 323 + pow2Z 323 ≤ 4 * pow2Z 323 := by
          have h := rat_add_le_left (pow2Z 323 + pow2Z 323 + pow2Z 323)
            (Rat.le_of_lt (pow2Z_pos 323))
          rw [Rat.add_zero] at h
          have he4 : pow2Z 323 + pow2Z 323 + pow2Z 323 + pow2Z 323 = 4 * pow2Z 323 := by
            rw [show (4 : Rat) = 3 + 1 from Rat.natCast_add 3 1,
              show (3 : Rat) = 2 + 1 from Rat.natCast_add 2 1,
              show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1,
              Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]
          rwa [he4] at h
        exact Rat.le_trans h1 h34
      have hle : M0.abs ≤ P0.abs + eta64 + P0.abs :=
        Rat.le_trans ht (rat_add_le_right P0.abs (Rat.le_trans hm (rat_add_le_right _ hu)))
      rw [← h325] at h3
      exact Rat.le_trans (Rat.le_trans hle h3) (pow2Z_le_of_le (by decide))
    have ht := rat_abs_add_le (f64ValRat dotVal)
      (f64ValRat (f64Mul (sb.cn2Ws.getD j0.val 0#64) (sb.betaWs.getD j0.val 0#64)))
    exact Rat.le_trans ht
      (pow2Z_sum_le_z hdAbs hb2Abs (k := 900) (c := 950) (by decide) (by decide) (by decide))
  have hcJEq := floatResultRel_eq_pack_of_res_not_nan hcJRel hcJNO.1
  have hlpNO := fadd_nearestOrOverflow hC0.1 hgwF
  have hlpF : f64IsFinite (f64Add (pb.lpWs.getD j0.val 0#64) gw) = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlpNO.2
      (pow2Z_le_lt_maxFinP_1000 (e := 950) ?_ (by decide))
    rw [hC0.2.1, hgwV, rat_abs_of_nn (Rat.add_nonneg (P.hlamPos j0) (Rat.le_of_lt hgwPos))]
    exact Rat.le_trans (pow2Z_sum_le_z (Rat.le_trans (T2.R.hlam j0).1 T2.R.hNoOverflow.2.2.2.1)
      (Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1) (k := 100) (c := 101)
      (by decide) (by decide) (by decide)) (pow2Z_le_of_le (by decide))
  have hlnNO := fadd_nearestOrOverflow hC0.2.2.1 hgwF
  have hlnF : f64IsFinite (f64Add (pb.lnWs.getD j0.val 0#64) gw) = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlnNO.2
      (pow2Z_le_lt_maxFinP_1000 (e := 950) ?_ (by decide))
    rw [hC0.2.2.2.1, hgwV, rat_abs_of_nn (Rat.add_nonneg (P.hlamNeg j0) (Rat.le_of_lt hgwPos))]
    exact Rat.le_trans (pow2Z_sum_le_z (Rat.le_trans (T2.R.hlam j0).2 T2.R.hNoOverflow.2.2.2.1)
      (Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1) (k := 100) (c := 101)
      (by decide) (by decide) (by decide)) (pow2Z_le_of_le (by decide))
  have hlpEq := floatResultRel_eq_pack_of_res_not_nan hlpRel hlpNO.1
  have hlnEq := floatResultRel_eq_pack_of_res_not_nan hlnRel hlnNO.1
  have haJNO := fadd_nearestOrOverflow hlj2F hC0.2.2.2.2.1
  have haJF : f64IsFinite
      (f64Add (sb.cn2Ws.getD j0.val 0#64) (pb.rhoWs.getD j0.val 0#64)) = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haJNO.2
      (pow2Z_le_lt_maxFinP_1000 (e := 950) ?_ (by decide))
    rw [rat_abs_of_nn (Rat.add_nonneg hcn2j.2.1 (hC0.2.2.2.2.2.1.symm ▸ P.hrho j0))]
    exact Rat.le_trans (pow2Z_sum_le_z hlj2Ub (by
      rw [hC0.2.2.2.2.2.1]; exact Rat.le_trans (T2.R.hrhoHi j0) T2.R.hNoOverflow.2.2.2.2.1)
      (k := 223) (c := 224) (by decide) (by decide) (by decide)) (pow2Z_le_of_le (by decide))
  have haJEq := floatResultRel_eq_pack_of_res_not_nan haJRel haJNO.1
  have haJPos : 0 < f64ValRat (f64Add (sb.cn2Ws.getD j0.val 0#64) (pb.rhoWs.getD j0.val 0#64)) := by
    have hrel := fadd_exact_subnormal_relErr hlj2F hC0.2.2.2.2.1 haJF
    rw [hC0.2.2.2.2.2.1, rat_abs_of_nn (Rat.add_nonneg hcn2j.2.1 (P.hrho j0)),
      rat_abs_le_iff] at hrel
    have h12 : (1 / 2 : Rat) ≤ 1 - u64 := by
      have h := rat_add_le_left (1 : Rat) (Rat.neg_le_neg u64_le_half_z)
      rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at h
      have hhh : (1 : Rat) - 1 / 2 = 1 / 2 := by
        rw [Rat.div_def 1 2, Rat.one_mul, Rat.sub_eq_add_neg,
          show (1 : Rat) = (2 : Rat)⁻¹ + (2 : Rat)⁻¹ by
            rw [← Rat.one_mul (2 : Rat)⁻¹, ← Rat.add_mul,
              show (1 : Rat) + 1 = 2 from (Rat.natCast_add 1 1).symm,
              Rat.mul_inv_cancel 2 (by decide)],
          Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rwa [hhh] at h
    have hS := Rat.add_nonneg hcn2j.2.1 (P.hrho j0)
    have hLo : (1 / 2 : Rat) * (f64ValRat (sb.cn2Ws.getD j0.val 0#64) + P.rho j0) ≤
        f64ValRat (f64Add (sb.cn2Ws.getD j0.val 0#64) (pb.rhoWs.getD j0.val 0#64)) := by
      have h1 := rat_add_le_right (f64ValRat (sb.cn2Ws.getD j0.val 0#64) + P.rho j0) hrel.1
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
        Rat.add_comm (-(u64 * _)), ← Rat.sub_eq_add_neg,
        show (f64ValRat (sb.cn2Ws.getD j0.val 0#64) + P.rho j0) -
          u64 * (f64ValRat (sb.cn2Ws.getD j0.val 0#64) + P.rho j0) =
          (1 - u64) * (f64ValRat (sb.cn2Ws.getD j0.val 0#64) + P.rho j0) by
            rw [rat_sub_mul, Rat.one_mul]] at h1
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h12 hS) h1
    have hPos : 0 < (1 / 2 : Rat) * (f64ValRat (sb.cn2Ws.getD j0.val 0#64) + P.rho j0) := by
      have hSp : 0 < f64ValRat (sb.cn2Ws.getD j0.val 0#64) + P.rho j0 := by
        have h := rat_add_le_right (P.rho j0) hcn2j.2.1; rw [Rat.zero_add] at h
        exact rat_lt_of_lt_of_le (T2.hρPos j0) h
      have hHalf : (0 : Rat) < 1 / 2 := by
        rw [Rat.div_def 1 2, Rat.one_mul]; exact Rat.inv_pos.mpr (by decide)
      exact Rat.mul_pos hHalf hSp
    exact rat_lt_of_lt_of_le hPos hLo
  have hcErr := t2_coord_cJ_err T2.R j0 (Nat.le_of_lt j0.isLt) hcn2 hβ0Fin hβ0Bd
    (hj0Eq ▸ hr0Drift) hdotF hdotErr hlj2bF hcJF
  have hlpErr : (f64ValRat (f64Add (pb.lpWs.getD j0.val 0#64) gw) -
      (P.lamPos j0 + P.gWeight gF)).abs ≤ u64 * (T2.R.M_lam + T2.R.M_w) + eta64 := by
    have hm := fadd_mixedRnErr hC0.1 hgwF hlpF; unfold MixedRnErr at hm
    rw [hC0.2.1, hgwV, rat_abs_of_nn (Rat.add_nonneg (P.hlamPos j0) (Rat.le_of_lt hgwPos))] at hm
    have h1 := Rat.mul_le_mul_of_nonneg_left
      (rat_add_le_add (T2.R.hlam j0).1 (T2.R.hgwHi gF)) (Rat.le_of_lt u64_pos)
    exact Rat.le_trans hm (rat_add_le_right eta64 h1)
  have hlnErr : (f64ValRat (f64Add (pb.lnWs.getD j0.val 0#64) gw) -
      (P.lamNeg j0 + P.gWeight gF)).abs ≤ u64 * (T2.R.M_lam + T2.R.M_w) + eta64 := by
    have hm := fadd_mixedRnErr hC0.2.2.1 hgwF hlnF; unfold MixedRnErr at hm
    rw [hC0.2.2.2.1, hgwV,
      rat_abs_of_nn (Rat.add_nonneg (P.hlamNeg j0) (Rat.le_of_lt hgwPos))] at hm
    have h1 := Rat.mul_le_mul_of_nonneg_left
      (rat_add_le_add (T2.R.hlam j0).2 (T2.R.hgwHi gF)) (Rat.le_of_lt u64_pos)
    exact Rat.le_trans hm (rat_add_le_right eta64 h1)
  have ⟨hNew0, hcLeLp, hNegLnLeC, hSoftSing⟩ :=
    t2_sgl_inactive_singleton_prox_eq_zero T2 gF hKind hgwPos hs0 hsz1 j0 hj0Eq hβNear hIdentFp
      (aJ := f64Add (sb.cn2Ws.getD j0.val 0#64) (pb.rhoWs.getD j0.val 0#64))
      hcJF hlpF hlnF hC0.2.2.2.2.2.2.1 hC0.2.2.2.2.2.2.2 hcErr hlpErr hlnErr
  have hZeroBox0 : T2.loVal j0 ≤ 0 ∧ 0 ≤ T2.hiVal j0 :=
    (t2_sgl_inactive_snorm_le_gw T2 gF hKind hgwPos hs0 (Lg := 0) Rat.le_refl
      (Rat.le_of_lt T2.R.hLmaxPos) hβNear hIdentFp).1 j0
      (hj0Eq ▸ Nat.le_refl _) (hj0Eq ▸ P.hgPtrMono gF)
  have hGoodSing : ProxInputsOptGood cJ aJ lpEff lnEff
      (pb.loWs.getD j0.val 0#64) (pb.hiWs.getD j0.val 0#64) :=
    ⟨hcJEq.symm ▸ hcJF, haJEq.symm ▸ haJF, haJEq.symm ▸ haJPos, hlpEq.symm ▸ hlpF,
      hlnEq.symm ▸ hlnF,
      not_iv_is_nan_of_lo hC0.2.2.2.2.2.2.1, not_iv_is_nan_of_hi hC0.2.2.2.2.2.2.2,
      fun hgt => False.elim (by rw [hcJEq, hlpEq] at hgt; exact Rat.not_lt.mpr hcLeLp hgt),
      fun hlt => False.elim (by rw [hcJEq, hlnEq] at hlt; exact Rat.not_lt.mpr hNegLnLeC hlt)⟩
  exact ⟨Or.inl hGoodSing, by rw [hcJEq, haJEq, hlpEq, hlnEq, hNew0], hZeroBox0, hSoftSing⟩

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
    (hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R mem)
    (hQ : BoxP (∀ (md : BitVec 64) (b' r' bt' : List (BitVec 64)) (ml : Mem 64),
      b'.length = P.p → r'.length = P.n → bt'.length = P.p →
      SglMem probPtr stPtr ps pb st sb b' r' bt' R ml →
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
  have hpM := P.hp.2
  have hg01 : g0.toNat < g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ P.hgPtrMono gF
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ P.g1_le_p gF
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hColX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0gt0 : fcmpLeaf .gt .d 0#64 0#64 = false := by decide
  unfold sglZLoop2Sub
  fsteps_straight
  refine wp_loop_inv (ts := [i64, f64])
    (fun (j2, _, ()) ml => g0.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1.toNat ∧
      ∃ b2 r2 : List (BitVec 64), b2.length = P.p ∧ r2.length = P.n ∧
        SglMem probPtr stPtr ps pb st sb b2 r2 btL R ml ∧
        let β2 : RVec P.p := fun c => f64ValRat (b2.getD c.val 0#64)
        (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < j2.toNat) →
          b2.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
        (∀ c : Fin P.p, f64IsFinite (b2.getD c.val 0#64) = true) ∧ P.BoxFeas β2 ∧
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < j2.toNat → β2 c = 0) ∧
        (∀ i : Fin P.n, f64IsFinite (r2.getD i.val 0#64) = true) ∧
        (∀ i : Fin P.n,
          (f64ValRat (r2.getD i.val 0#64) - P.res β2 i).abs ≤ tier2DriftBound T2.R j2.toNat))
    (fun (j2, _, ()) _ => g1.toNat - j2.toNat)
    (fun J2 hJ2 => by
      fsteps_straight
      exact hJ2 (g0, 0#64, ()) mem ⟨Nat.le_refl _, Nat.le_of_lt hg01, sb.betaWs, sb.rWs, hbL, hrL,
        hm0, fun _ _ => rfl, hβ0Fin, hBox0,
        fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (hg0Eq ▸ h2)) (Nat.lt_irrefl _),
        hr0Fin, hg0Eq.symm ▸ hr0Drift⟩)
    (fun J2 (j2, md2, ()) ml hinv2 ih2 => ?_)
  clear hm0
  rcases hinv2 with ⟨hg0j2, hj2g1, b2, r2, hb2L, hr2L, hm2, hLoc2, hβ2Fin, hBox2, hZero2,
    hr2Fin, hr2Drift⟩
  let β2 : RVec P.p := fun c => f64ValRat (b2.getD c.val 0#64)
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hj2Lt : j2.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hj2p : j2.toNat < P.p := Nat.lt_of_lt_of_le hj2Lt hg1p
    let jF : Fin P.p := ⟨j2.toNat, hj2p⟩
    have hjb2 : j2.toNat < b2.length := hb2L.symm ▸ hj2p
    have hjlo : j2.toNat < pb.loWs.length := hloL.symm ▸ hj2p
    have hjhi : j2.toNat < pb.hiWs.length := hhiL.symm ▸ hj2p
    have hCj := hCoord jF
    have hloG : pb.loWs[j2.toNat]'hjlo = pb.loWs.getD jF.val 0#64 :=
      getElem_eq_getD pb.loWs 0#64 hjlo rfl
    have hhiG : pb.hiWs[j2.toNat]'hjhi = pb.hiWs.getD jF.val 0#64 :=
      getElem_eq_getD pb.hiWs 0#64 hjhi rfl
    have holdG : b2[j2.toNat]'hjb2 = b2.getD jF.val 0#64 := getElem_eq_getD b2 0#64 hjb2 rfl
    have hloFin := decodeLo_some_some (T2.hlo jF ▸ hCj.2.2.2.2.2.2.1)
    have hhiFin := decodeHi_some_some (T2.hhi jF ▸ hCj.2.2.2.2.2.2.2)
    have hzb := hZeroBox jF (hg0Eq ▸ hg0j2) (hg1Eq ▸ hj2Lt)
    have hloNG : fcmpLeaf .lt .d 0#64 (pb.loWs[j2.toNat]'hjlo) = false := by
      rw [hloG]; by_cases ht : fcmpLeaf .lt .d 0#64 (pb.loWs.getD jF.val 0#64) = true
      · exfalso; have h1 := (fcmpLeaf_eq_rat_lt f64IsFinite_zero hloFin.1).mp ht
        rw [f64ValRat_zero, hloFin.2] at h1; exact Rat.not_lt.mpr hzb.1 h1
      · exact Bool.eq_false_iff.mpr ht
    have hhiNG : fcmpLeaf .gt .d 0#64 (pb.hiWs[j2.toNat]'hjhi) = false := by
      rw [hhiG]; by_cases ht : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD jF.val 0#64) = true
      · exfalso; have h1 := (fcmpLeaf_eq_rat_gt f64IsFinite_zero hhiFin.1).mp ht
        rw [f64ValRat_zero, hhiFin.2] at h1; exact Rat.not_lt.mpr hzb.2 h1
      · exact Bool.eq_false_iff.mpr ht
    have hloN' : ¬((9218868437227405312#64 : BitVec 64).toNat <
        (pb.loWs[j2.toNat]'hjlo &&& 9223372036854775807#64).toNat) :=
      hloG ▸ decodeLoBound_not_nan hCj.2.2.2.2.2.2.1
    have hhiN' : ¬((9218868437227405312#64 : BitVec 64).toNat <
        (pb.hiWs[j2.toNat]'hjhi &&& 9223372036854775807#64).toNat) :=
      hhiG ▸ decodeHiBound_not_nan hCj.2.2.2.2.2.2.2
    fsteps_straight
    refine wp_sgl_ld_st 9 st.pBeta hm2 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_sgl_ld_beta j2 hm2 rfl hjb2 ?_; fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun (nb, ()) => nb = 0#64)
      (fun Jnb hJnb => by
        fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun (nb2, ()) => nb2 = 0#64)
          (fun Jnb2 hJnb2 => by
            fsteps_straight; refine wp_jnz_f h0gt0 ?_; fsteps_straight
            refine wp_sgl_ld_prob 8 ps.pLo hm2 rfl (by decide) rfl ?_; fsteps_straight
            refine wp_sgl_ld_lo j2 hm2 rfl hjlo ?_; fsteps_straight
            refine wp_sgl_ld_prob 9 ps.pHi hm2 rfl (by decide) rfl ?_; fsteps_straight
            refine wp_sgl_ld_hi j2 hm2 rfl hjhi ?_; fsteps_straight
            refine wp_join_same_eb (ts := [f64]) (fun (cl, ()) => cl = 0#64)
              (fun Jcl hJcl => by
                refine wp_join0_same_eb False
                  (fun _ _ => by
                    fsteps_straight; refine wp_jnz_f (by decide) ?_; fsteps_straight
                    refine wp_jnz_f (decide_eq_false_iff_not.mpr hloN') ?_; fsteps_straight
                    refine wp_jnz_f (decide_eq_false_iff_not.mpr hhiN') ?_; fsteps_straight
                    refine wp_jnz_f hloNG ?_; fsteps_straight
                    refine wp_jnz_f hhiNG ?_; fsteps_straight; exact hJcl (0#64, ()) rfl)
                  (fun _ hF => False.elim hF))
              (fun _ (cl, ()) hcl => by
                dsimp only [Blocks.get] at *; fsteps_straight; exact hJnb2 (cl, ()) hcl))
          (fun _ (nb2, ()) hnb2 => by
            dsimp only [Blocks.get] at *; fsteps_straight; exact hJnb (nb2, ()) hnb2))
      (fun _ (nb, ()) hnbEq => ?_)
    dsimp only [Blocks.get] at hnbEq ⊢; subst hnbEq
    fsteps_straight; rename_i hdiffRel; revert r hdiffRel; intro diff hdiffRel
    rw [holdG] at hdiffRel
    have hβ2Bd : ∀ c : Fin P.p, (β2 c).abs ≤ T2.R.M_β := boxFeas_abs_le_Mβ T2 hBox2
    have hAxpyStep := tier2_axpy_drift_step T2.R jF hβ2Bd (hβ2Fin jF) rfl f64IsFinite_zero
      (by rw [f64ValRat_zero, show (0 : Rat).abs = 0 by decide]; exact T2.R.hMβ)
      hr2Fin hr2Drift (fun i => hColX i jF)
    have hdiffEq : diff = f64Sub 0#64 (b2.getD jF.val 0#64) :=
      floatResultRel_eq_pack_of_res_not_nan hdiffRel hAxpyStep.1
    have hdiffF : f64IsFinite diff = true := hdiffEq.symm ▸ hAxpyStep.2.1
    have hBoxNext : P.BoxFeas (setCoord β2 jF 0) := fun c => by
      unfold setCoord; by_cases hc : c = jF
      · subst hc; simp only [↓reduceIte]; rw [T2.hlo jF, T2.hhi jF]; exact hzb
      · simp only [hc, ↓reduceIte]; exact hBox2 c
    refine wp_join_group (ts := [f64])
      (fun _ ml3 => ∃ b3 r3 : List (BitVec 64), b3.length = P.p ∧ r3.length = P.n ∧
        SglMem probPtr stPtr ps pb st sb b3 r3 btL R ml3 ∧
        let β3 : RVec P.p := fun c => f64ValRat (b3.getD c.val 0#64)
        (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < j2.toNat + 1) →
          b3.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
        (∀ c : Fin P.p, f64IsFinite (b3.getD c.val 0#64) = true) ∧ P.BoxFeas β3 ∧
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < j2.toNat + 1 → β3 c = 0) ∧
        (∀ i : Fin P.n, f64IsFinite (r3.getD i.val 0#64) = true) ∧
        (∀ i : Fin P.n,
          (f64ValRat (r3.getD i.val 0#64) - P.res β3 i).abs ≤ tier2DriftBound T2.R (j2.toNat + 1)))
      (fun _ (md3, ()) ml3 ⟨b3, r3, hb3, hr3, hm3, hL3, hF3, hB3, hZ3, hrF3, hrD3⟩ => by
        fsteps_straight
        have hst := bv64_step_le hj2Lt hg1p hpM
        refine ih2 (j2 + 1, md3, ()) ml3 hst.2.1 ?_
        dsimp only; rw [hst.1]
        exact ⟨Nat.le_trans hg0j2 (Nat.le_succ _), hst.1 ▸ hst.2.2, b3, r3, hb3, hr3, hm3,
          hL3, hF3, hB3, hZ3, hrF3, hrD3⟩)
      (fun J3 hJ3 => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hdT => ?_) (fun hdF => ?_)
    · dsimp only [Arg.val] at hdT
      have hdiffNZ : f64ValRat diff ≠ 0 := fun h0 => by
        have hc := (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mp hdT
        rw [f64ValRat_zero] at hc; exact hc h0
      fsteps_straight; refine wp_sgl_ld_st 9 st.pBeta hm2 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_sgl_st_beta j2 hm2 rfl hjb2 fun m3 hm3 => ?_; fsteps_straight
      refine wp_sgl_ld_st 15 st.pR hm3 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_sgl_ld_prob 3 ps.pX hm3 rfl (by decide) rfl ?_; fsteps_straight
      refine axpy_sgl_wp hAxpy rfl hm3 hVal hj2p hr2L fun r3 m4 hr3L hm4 hFma => ?_
      fsteps_straight
      refine wp_join_same (ts := [f64]) (fun _ => True)
        (fun _ (md3, ()) _ => by
          fsteps_straight
          let pk := b2.set jF.val 0#64
          have hβ3Eq : (fun c : Fin P.p => f64ValRat (pk.getD c.val 0#64)) = setCoord β2 jF 0 := by
            funext c; dsimp only [pk]; unfold setCoord; by_cases hc : c = jF
            · subst hc; simp only [↓reduceIte]
              rw [getD_set_self b2 jF.val 0#64 0#64 hjb2, f64ValRat_zero]
            · have hne : c.val ≠ jF.val := fun h => hc (Fin.ext h)
              simp only [hc, ↓reduceIte]; rw [getD_set_ne b2 jF.val c.val 0#64 0#64 hne]
          have hr3All : ∀ i : Fin P.n, f64IsFinite (r3.getD i.val 0#64) = true ∧
              (f64ValRat (r3.getD i.val 0#64) - P.res (setCoord β2 jF 0) i).abs ≤
                tier2DriftBound T2.R (j2.toNat + 1) := by
            intro i
            have hfma := hFma i (by dsimp only [Arg.val]; rwa [f64IsFinite_fneg]) (hr2Fin i)
            have hd := hAxpyStep.2.2.2 i; rw [← hdiffEq, f64ValRat_zero] at hd
            simp only [hdiffNZ, ↓reduceIte] at hd; rw [hfma]; exact hd
          refine hJ3 (md3, ()) m4 ⟨pk, r3, (List.length_set).trans hb2L, hr3L, hm4, ?_, ?_,
            hβ3Eq.symm ▸ hBoxNext, ?_, fun i => (hr3All i).1, fun i => hβ3Eq.symm ▸ (hr3All i).2⟩
          · intro c hc
            have hne : c.val ≠ jF.val := fun h =>
              hc ⟨h.symm ▸ hg0Eq ▸ hg0j2, h.symm ▸ Nat.lt_succ_self _⟩
            rw [getD_set_ne b2 jF.val c.val 0#64 0#64 hne]
            exact hLoc2 c fun h => hc ⟨h.1, Nat.lt_succ_of_lt h.2⟩
          · intro c; by_cases hcj : c.val = jF.val
            · rw [hcj, getD_set_self b2 jF.val 0#64 0#64 hjb2]; exact f64IsFinite_zero
            · rw [getD_set_ne b2 jF.val c.val 0#64 0#64 hcj]; exact hβ2Fin c
          · intro c hc0 hc1
            change (fun c : Fin P.p => f64ValRat (pk.getD c.val 0#64)) c = 0
            rw [hβ3Eq]; unfold setCoord; by_cases hcj : c = jF
            · subst hcj; simp
            · simp only [hcj, ↓reduceIte]
              have hne : c.val ≠ j2.toNat := fun h => hcj (Fin.ext h)
              exact hZero2 c hc0 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc1) hne))
        (fun Jmd hJmd => by
          fsteps_straight
          exact wp_jnz_split (fun _ => by fsteps_straight; exact hJmd _ trivial)
            (fun _ => by fsteps_straight; exact hJmd _ trivial))
    · change fcmpLeaf .ne .d diff 0#64 = false at hdF
      have hdiffZ : f64ValRat diff = 0 := by
        by_cases hz : f64ValRat diff = 0; · exact hz
        · exfalso
          have hc := (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mpr
            (by rw [f64ValRat_zero]; exact hz)
          rw [hc] at hdF; cases hdF
      have holdZ : β2 jF = 0 := by
        have h := hAxpyStep.2.2.1.mp (hdiffEq ▸ hdiffZ); rw [f64ValRat_zero] at h; exact h.symm
      have hβ3Eq : β2 = setCoord β2 jF 0 := by
        funext c; unfold setCoord; by_cases hc : c = jF
        · subst hc; simp [holdZ]
        · simp [hc]
      have hr3D : ∀ i : Fin P.n, (f64ValRat (r2.getD i.val 0#64) - P.res β2 i).abs ≤
          tier2DriftBound T2.R (j2.toNat + 1) := by
        intro i; have hd := hAxpyStep.2.2.2 i; rw [← hdiffEq, f64ValRat_zero] at hd
        simp only [hdiffZ, ↓reduceIte] at hd; rw [hβ3Eq]; exact hd.2
      fsteps_straight
      refine hJ3 (md2, ()) ml ⟨b2, r2, hb2L, hr2L, hm2,
        fun c hc => hLoc2 c fun h => hc ⟨h.1, Nat.lt_succ_of_lt h.2⟩,
        hβ2Fin, hBox2, ?_, hr2Fin, hr3D⟩
      intro c hc0 hc1; by_cases hcj : c = jF
      · subst hcj; exact holdZ
      · exact hZero2 c hc0 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc1) fun h => hcj (Fin.ext h))
  · fsteps_straight
    have hj2Eq : j2.toNat = P.g1 gF := hg1Eq ▸ eq_of_le_of_not_ult hj2g1 hGeB
    rw [hj2Eq] at hLoc2 hZero2 hr2Drift
    have hβEq : (fun c : Fin P.p => f64ValRat (b2.getD c.val 0#64)) =
        P.setBlock gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) (fun _ => 0) := by
      funext c; unfold UnifiedProb.setBlock; by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]; exact hZero2 c hr.1 hr.2
      · simp only [hr, ↓reduceIte]; rw [hLoc2 c hr]
    have hDesc := t2_sgl_inactive_zero_descent P gF hLgGe hKind hgwPos hs0NB hSoftLe
    exact hQ.unbox md2 b2 r2 btL ml hb2L hr2L hbtL hm2 hLoc2 hβ2Fin hBox2 hr2Fin hr2Drift hZero2
      ⟨P.setNorm sInit gF 0, hβEq.symm ▸ hDesc.1, hDesc.2.1, hβEq.symm ▸ hDesc.2.2⟩

private def SglZLoop1Inv (probPtr stPtr g0 g1 LgW : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop)
    (unif zbox : Bool) (sSq j : BitVec 64) (ml : Mem 64) : Prop :=
  g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
  (g0.toNat < j.toNat → unif = false) ∧ zbox = true ∧
  ∃ btL : List (BitVec 64), btL.length = P.p ∧
    SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R ml ∧
    (fcmpLeaf .gt .d LgW 0#64 = true →
      f64IsFinite sSq = true ∧ 0 ≤ f64ValRat sSq ∧
      ∃ sVec : RVec P.p,
        (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < j.toNat →
          (sVec k - ratSoftAsym (P.lamPos k) (P.lamNeg k)
            (f64ValRat LgW * f64ValRat (sb.betaWs.getD k.val 0#64) +
              P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) k)).abs ≤
            T2.R.δ_z + u64 * (T2.R.M_z + T2.R.δ_z)) ∧
        rangeSum (P.g0 gF) j.toNat (fun k => ratSq (sVec k)) ≤
          ((j.toNat - P.g0 gF : Nat) : Rat) * pow2Z 920 ∧
        ratPow (1 - u64) (j.toNat - P.g0 gF + 1) * rangeSum (P.g0 gF) j.toNat (fun k =>
          ratSq (sVec k)) - ((j.toNat - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq ∧
        f64ValRat sSq ≤ ratPow (1 + u64) (j.toNat - P.g0 gF + 1) *
          rangeSum (P.g0 gF) j.toNat (fun k => ratSq (sVec k)) +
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
    (hmL : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R ml)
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
  have hpM := P.hp.2
  have hg1p : g1.toNat ≤ P.p := hg1G.symm ▸ P.g1_le_p gF
  have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
  let jF : Fin P.p := ⟨j.toNat, hjp⟩
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjb : j.toNat < sb.betaWs.length := hbL.symm ▸ hjp
  have hjbt : j.toNat < btL.length := hbtLL.symm ▸ hjp
  have hjlp : j.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
  have hjln : j.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
  have hjrho : j.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjp
  have hjlo : j.toNat < pb.loWs.length := hloL.symm ▸ hjp
  have hjhi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjp
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  have hlpG : pb.lpWs[j.toNat]'hjlp = pb.lpWs.getD jF.val 0#64 :=
    getElem_eq_getD pb.lpWs 0#64 hjlp rfl
  have hlnG : pb.lnWs[j.toNat]'hjln = pb.lnWs.getD jF.val 0#64 :=
    getElem_eq_getD pb.lnWs 0#64 hjln rfl
  have hbG : sb.betaWs[j.toNat]'hjb = sb.betaWs.getD jF.val 0#64 :=
    getElem_eq_getD sb.betaWs 0#64 hjb rfl
  subst hgradEq
  unfold sglZLoop1PostGjSub
  fsteps_straight
  refine wp_sgl_st_betaTmp_off g0 j hmL rfl hjbt fun m1 hm1 => ?_; clear hmL
  fsteps_straight; refine wp_sgl_ld_st 9 st.pBeta hm1 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_beta j hm1 rfl hjb ?_; fsteps_straight
  rename_i p1 hp1Rel hzjRel; revert r hzjRel; intro zj hzjRel
  rw [hbG] at hp1Rel
  refine wp_join_same_eb (ts := [f64])
    (fun (sj, ()) => fcmpLeaf .gt .d LgW 0#64 = true →
      sj = sglSoftFl zj (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64))
    (fun Jsj hJsj => by
      fsteps_straight
      refine wp_sgl_ld_prob 5 ps.pLamPos hm1 rfl (by decide) rfl ?_; fsteps_straight
      refine wp_sgl_ld_lp j hm1 rfl hjlp ?_; fsteps_straight
      refine wp_jnz_split (fun hgt => ?_) (fun hgtF => ?_)
      · dsimp only [Arg.val] at hgt; fsteps_straight
        refine wp_sgl_ld_prob 5 ps.pLamPos hm1 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_sgl_ld_lp j hm1 rfl hjlp ?_; fsteps_straight
        rename_i hSubRel; revert r hSubRel; intro rSub hSubRel
        refine hJsj (rSub, ()) fun hLgGt => ?_
        have ⟨hgjF, hgjErr⟩ := hgjSpec hLgGt
        have hzs := sgl_zj_sj_pure T2.R hLgF hLgNN hLgLe (hβ0Fin jF) rfl hβ0Bd hgjF hgjErr
          hCj.1 hCj.2.1 hCj.2.2.1 hCj.2.2.2.1
        have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hzs.1; rw [hp1Eq] at hzjRel
        have hzjEq := floatResultRel_eq_pack_of_res_not_nan hzjRel hzs.2.2.1
        have hzjDef : zj = f64Add (f64Mul LgW (sb.betaWs.getD jF.val 0#64)) gj := hzjEq
        rw [hlpG] at hgt hSubRel
        have hltR := (fcmpLeaf_eq_rat_gt (hzjDef.symm ▸ hzs.2.2.2.1) hCj.1).mp hgt
        unfold sglSoftFl; rw [hgt]; simp only [↓reduceIte]
        have hnn := hzs.2.2.2.2.2.2.2.1 (by rw [← hzjDef]; exact hltR)
        rw [← hzjDef] at hnn; exact floatResultRel_eq_pack_of_res_not_nan hSubRel hnn
      · dsimp only [Arg.val] at hgtF; rw [hlpG] at hgtF; fsteps_straight
        refine wp_join_same_eb (ts := [f64])
          (fun (sj2, ()) => fcmpLeaf .gt .d LgW 0#64 = true →
            sj2 = (if fcmpLeaf .lt .d zj (pb.lnWs.getD jF.val 0#64 ^^^ ivSignMask)
              then f64Add zj (pb.lnWs.getD jF.val 0#64) else 0#64))
          (fun Jsj2 hJsj2 => by
            fsteps_straight
            refine wp_sgl_ld_prob 6 ps.pLamNeg hm1 rfl (by decide) rfl ?_; fsteps_straight
            refine wp_sgl_ld_ln j hm1 rfl hjln ?_; fsteps_straight
            refine wp_jnz_split (fun hlt => ?_) (fun hltF => ?_)
            · change fcmpLeaf .lt .d zj (pb.lnWs[j.toNat]'hjln ^^^ ivSignMask) = true at hlt
              fsteps_straight
              refine wp_sgl_ld_prob 6 ps.pLamNeg hm1 rfl (by decide) rfl ?_; fsteps_straight
              refine wp_sgl_ld_ln j hm1 rfl hjln ?_; fsteps_straight
              rename_i hAddRel; revert r hAddRel; intro rAdd hAddRel
              refine hJsj2 (rAdd, ()) fun hLgGt => ?_
              have ⟨hgjF, hgjErr⟩ := hgjSpec hLgGt
              have hzs := sgl_zj_sj_pure T2.R hLgF hLgNN hLgLe (hβ0Fin jF) rfl hβ0Bd hgjF hgjErr
                hCj.1 hCj.2.1 hCj.2.2.1 hCj.2.2.2.1
              have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hzs.1; rw [hp1Eq] at hzjRel
              have hzjEq := floatResultRel_eq_pack_of_res_not_nan hzjRel hzs.2.2.1
              have hzjDef : zj = f64Add (f64Mul LgW (sb.betaWs.getD jF.val 0#64)) gj := hzjEq
              rw [hlnG] at hlt hAddRel
              have hltR : f64ValRat zj < -f64ValRat (pb.lnWs.getD jF.val 0#64) := by
                rw [← f64ValRat_neg]
                exact (fcmpLeaf_eq_rat_lt (hzjDef.symm ▸ hzs.2.2.2.1)
                  (by rw [f64IsFinite_fneg]; exact hCj.2.2.1)).mp hlt
              rw [hlt]; simp only [↓reduceIte]
              have hnn := hzs.2.2.2.2.2.2.2.2.1 (by rw [← hzjDef]; exact hltR)
              rw [← hzjDef] at hnn; exact floatResultRel_eq_pack_of_res_not_nan hAddRel hnn
            · change fcmpLeaf .lt .d zj (pb.lnWs[j.toNat]'hjln ^^^ ivSignMask) = false at hltF
              fsteps_straight; refine hJsj2 (0#64, ()) fun _ => ?_
              rw [hlnG] at hltF; rw [hltF]; rfl)
          (fun _ (sj2, ()) hsj2 => by
            dsimp only [Blocks.get] at *; fsteps_straight
            refine hJsj (sj2, ()) fun hLgGt => ?_
            unfold sglSoftFl; rw [hgtF]; exact hsj2 hLgGt))
    (fun _ (sj, ()) hsjEq => ?_)
  dsimp only [Blocks.get] at *; fsteps_straight
  rename_i sqS hsqSRel hsSqRel; revert r hsSqRel; intro sSq' hsSqRel
  refine wp_sgl_ld_prob 7 ps.pRho hm1 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_rho j hm1 rfl hjrho ?_; fsteps_straight
  rename_i ha1Rel; revert r ha1Rel; intro a1 ha1Rel
  refine wp_sgl_ld_prob 5 ps.pLamPos hm1 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_lp j hm1 rfl hjlp ?_; fsteps_straight
  refine wp_sgl_ld_prob 6 ps.pLamNeg hm1 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_ln j hm1 rfl hjln ?_; fsteps_straight
  refine wp_sgl_ld_prob 8 ps.pLo hm1 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_lo j hm1 rfl hjlo ?_; fsteps_straight
  refine wp_sgl_ld_prob 9 ps.pHi hm1 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_hi j hm1 rfl hjhi ?_; fsteps_straight
  refine wp_join_same_eb (ts := [f64]) (fun _ => True)
    (fun Jxi hJxi => sgl_prox_entry_wp fun _ _ => hJxi _ trivial)
    (fun _ _ _ => ?_)
  dsimp only [Blocks.get] at *; fsteps_straight
  rename_i sqT hsqTRel htHiSqRel; revert r htHiSqRel; intro tHiSq' htHiSqRel
  have hst := bv64_step_le hjLt hg1p hpM
  refine ih1 (false, true, sSq', tHiSq', j + 1, ()) m1 hst.2.1 ?_
  dsimp only [SglZLoop1Inv]
  refine ⟨hst.1.symm ▸ Nat.le_trans hg0j (Nat.le_succ _), hst.2.2, fun _ => rfl, rfl,
    btL.set j.toNat gj, (List.length_set).trans hbtLL, hm1, fun hLgGt => ?_⟩
  obtain ⟨hsSqF, hsSqNN, sVec, hsVecErr, hSsBd, hSsLo, hSsHi⟩ := hSsqInv hLgGt
  have ⟨hgjF, hgjErr⟩ := hgjSpec hLgGt
  have hzs := sgl_zj_sj_pure T2.R hLgF hLgNN hLgLe (hβ0Fin jF) rfl hβ0Bd hgjF hgjErr
    hCj.1 hCj.2.1 hCj.2.2.1 hCj.2.2.2.1
  have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hzs.1; rw [hp1Eq] at hzjRel
  have hzjEq := floatResultRel_eq_pack_of_res_not_nan hzjRel hzs.2.2.1
  have hsjW := hsjEq hLgGt
  have hsubLe : j.toNat - P.g0 gF < bwenMaxDim :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le hjp hpM)
  have hssS := sgl_sumSq_step_pure (v := sj) (k := j.toNat - P.g0 gF) hsubLe hsSqF hsSqNN
    (by rw [hsjW, hzjEq]; exact hzs.2.2.2.2.2.2.2.2.2.1)
    (by rw [hsjW, hzjEq]; exact hzs.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) hSsBd hSsLo hSsHi
  have hsqSEq := floatResultRel_eq_pack_of_res_not_nan hsqSRel hssS.1; rw [hsqSEq] at hsSqRel
  have hsSq'Eq := floatResultRel_eq_pack_of_res_not_nan hsSqRel hssS.2.2.2.1
  let sVec' : RVec P.p := fun k => if k = jF then f64ValRat sj else sVec k
  have hSsEq : rangeSum (P.g0 gF) (j.toNat + 1) (fun k => ratSq (sVec' k)) =
      rangeSum (P.g0 gF) j.toNat (fun k => ratSq (sVec k)) + ratSq (f64ValRat sj) := by
    rw [rangeSum_step (hg0G ▸ hg0j) hjp]
    have h1 : rangeSum (P.g0 gF) j.toNat (fun k => ratSq (sVec' k)) =
        rangeSum (P.g0 gF) j.toNat (fun k => ratSq (sVec k)) :=
      rangeSum_congr fun k _ hk1 => by
        dsimp only [sVec']
        have hne : k ≠ jF := fun h => by subst h; exact Nat.lt_irrefl j.toNat hk1
        simp only [hne, ↓reduceIte]
    rw [h1]; dsimp only [sVec', jF]; simp
  have hsubStep : j.toNat + 1 - P.g0 gF = (j.toNat - P.g0 gF) + 1 :=
    Nat.sub_add_comm (hg0G ▸ hg0j)
  rw [hst.1, hsubStep]
  refine ⟨hsSq'Eq ▸ hssS.2.2.2.2.1, hsSq'Eq ▸ hssS.2.2.2.2.2.1, sVec', fun k hk0 hk1 => ?_,
    hSsEq ▸ hssS.2.2.2.2.2.2.2.1, hSsEq ▸ hsSq'Eq ▸ hssS.2.2.2.2.2.2.2.2.1,
    hSsEq ▸ hsSq'Eq ▸ hssS.2.2.2.2.2.2.2.2.2⟩
  by_cases hkj : k = jF
  · subst hkj; dsimp only [sVec']; simp only [↓reduceIte, hsjW, hzjEq]
    exact hzs.2.2.2.2.2.2.2.2.2.2.2.1
  · dsimp only [sVec']; simp only [hkj, ↓reduceIte]
    exact hsVecErr k hk0 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk1) fun h => hkj (Fin.ext h))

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
  fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
  refine wp_join_same_eb (ts := [f64]) (fun (ts, ()) => ts = 0#64)
    (fun Jts hJts => by
      fsteps_straight
      refine wp_jnz_split (fun hLgGt => ?_) (fun _ => by fsteps_straight; exact hJts (0#64, ()) rfl)
      dsimp only [Arg.val] at hLgGt
      obtain ⟨hsSqF, hsSqNN, sVec, hsVecErr, _, _, hSsHi⟩ := hSsqInv hLgGt
      have hdiffLe : P.g1 gF - P.g0 gF ≤ P.p := Nat.le_trans (Nat.sub_le _ _) hg1p
      have hpowLe := sglZ_ratPow_le_16pu (p := P.p) (k := P.g1 gF - P.g0 gF + 1)
        (Nat.add_le_add_right hdiffLe 1) hpM
      have hszLeP1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64) ≤
          16 * ((P.p : Rat) + 1) * eta64 := by
        have hp1 : (P.p : Rat) ≤ (P.p : Rat) + 1 := by
          have h := rat_add_le_left (P.p : Rat) (by decide : (0 : Rat) ≤ 1); rwa [Rat.add_zero] at h
        have h1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) + 1 :=
          Rat.le_trans (Rat.natCast_le_natCast.mpr hdiffLe) hp1
        have h2 := Rat.mul_le_mul_of_nonneg_right h1
          (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt eta64_pos))
        have h3 := Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 16)
          (Rat.mul_nonneg
            (Rat.add_nonneg (Rat.natCast_nonneg (a := P.p)) (by decide : (0 : Rat) ≤ 1))
            (Rat.le_of_lt eta64_pos))
        rw [← Rat.mul_assoc, ← Rat.mul_assoc] at h3
        rw [← Rat.mul_assoc ((P.p : Rat) + 1) 2 eta64, Rat.mul_comm ((P.p : Rat) + 1) 2] at h2
        exact Rat.le_trans h2 h3
      have hSsUb : f64ValRat sSq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) *
          rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (sVec k)) +
          16 * ((P.p : Rat) + 1) * eta64 := by
        have hm := Rat.mul_le_mul_of_nonneg_right hpowLe
          (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF)
            (f := fun k => ratSq (sVec k)) fun _ _ _ => ratSq_nonneg _)
        exact Rat.le_trans hSsHi (rat_add_le_add hm hszLeP1)
      have ⟨hsNormF, hsNormLe⟩ := (hSnormFn sVec hsVecErr).2 sSq hsSqF hsSqNN hSsUb
      have hsNormEq : sNorm = f64Sqrt sSq :=
        floatResultRel_eq_pack_of_res_not_nan hsNormRel (fsqrt_finite_of_nonneg hsSqF hsSqNN).1
      have hsLeGwBv : fcmpLeaf .le .d sNorm gw = true :=
        (fcmpLeaf_eq_rat_le (hsNormEq.symm ▸ hsNormF) hgwF).mpr
          (by rw [hsNormEq, hgwV]; exact hsNormLe)
      fsteps_straight
      refine wp_join0_same_eb False
        (fun _ _ => by
          fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight
          refine wp_jnz_t hsLeGwBv ?_; fsteps_straight; exact hJts (0#64, ()) rfl)
        (fun _ hF => False.elim hF))
    (fun _ (ts, ()) hts => by
      dsimp only [Blocks.get] at *; fsteps_straight; exact hJex (0#64, ts, ()) ⟨rfl, hts⟩)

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
    (_hsz2 : 2 ≤ P.g1 ⟨g.toNat, hg⟩ - P.g0 ⟨g.toNat, hg⟩)
    (hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem)
    (hQBox : BoxP (∀ (md : BitVec 64) (b' r' bt' : List (BitVec 64)) (ml : Mem 64),
      b'.length = P.p → r'.length = P.n → bt'.length = P.p →
      SglMem probPtr stPtr ps pb st sb b' r' bt' R ml →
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
  have hg01 : g0.toNat < g1.toNat := hg0'.symm ▸ hg1'.symm ▸ P.hgPtrMono gF
  have hg1p : g1.toNat ≤ P.p := hg1'.symm ▸ P.g1_le_p gF
  have hg0p : g0.toNat < P.p := Nat.lt_of_lt_of_le hg01 hg1p
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgltEff : g.toNat < sb.gfrobWs.length := hgfL.symm ▸ hg
  have hLgG : sb.gfrobWs[g.toNat]'hgltEff = sb.gfrobWs.getD gF.val 0#64 :=
    getElem_eq_getD sb.gfrobWs 0#64 hgltEff rfl
  have hgf := hgfrob.2 gF
  let LgW := sb.gfrobWs.getD gF.val 0#64
  have hLgF : f64IsFinite LgW = true := hgf.1
  have hLgGe : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ f64ValRat LgW := hgf.2.1
  have hLgNN : 0 ≤ f64ValRat LgW :=
    Rat.le_trans (rangeSum_nonneg fun _ _ _ => normSq_nonneg _) hLgGe
  have hLgLe : f64ValRat LgW ≤ T2.R.L_max := Rat.le_trans hgf.2.2 T2.R.hLmaxGe
  have hLgLt0F : fcmpLeaf .lt .d (sb.gfrobWs[g.toNat]'hgltEff) 0#64 = false := by
    rw [hLgG]; by_cases ht : fcmpLeaf .lt .d LgW 0#64 = true
    · exfalso; have h := (fcmpLeaf_eq_rat_lt hLgF f64IsFinite_zero).mp ht
      rw [f64ValRat_zero] at h; exact Rat.not_lt.mpr hLgNN h
    · exact Bool.eq_false_iff.mpr ht
  have hLgFinE : (sb.gfrobWs[g.toNat]'hgltEff &&& 9218868437227405312#64) ≠
      9218868437227405312#64 := (f64IsFinite_iff_expMask _).mp (hLgG.symm ▸ hLgF)
  have ⟨hZeroBox, hExactSoft, hSnormFn⟩ :=
    t2_sgl_inactive_snorm_le_gw T2 gF hKind hgwPos hs0 hLgNN hLgLe hβNear hIdentFp
  have hSoftLeGw : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k)
        (f64ValRat LgW * f64ValRat (sb.betaWs.getD k.val 0#64) +
          P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) k))) ≤ ratSq (P.gWeight gF) := by
    have hδPos := T2.hsc.1
    have hδLe : T2.δ_sc ≤ P.gWeight gF := by
      rcases ((T2.hsc.2.2.2.2 gF).2 hKind hgwPos).2 with hge | ⟨_, h1, _⟩
      · exact False.elim
          (Rat.not_lt.mpr (Rat.le_refl (a := 0)) (rat_lt_of_lt_of_le hδPos (hs0 ▸ hge)))
      · exact h1
    have h34NN : 0 ≤ (3 / 4 : Rat) * T2.δ_sc :=
      Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 3) (by decide : (0 : Rat) < 4))
        (Rat.le_of_lt hδPos)
    have h34Le : (3 / 4 : Rat) * T2.δ_sc ≤ P.gWeight gF := by
      have h34 : (3 / 4 : Rat) ≤ 1 := by
        have h :=
          rat_div_le_div_of_nonneg_right (by decide : (3 : Rat) ≤ 4) (by decide : (0 : Rat) < 4)
        rwa [Rat.div_def 4 4, Rat.mul_inv_cancel 4 (by decide)] at h
      have hm := Rat.mul_le_mul_of_nonneg_right h34 (Rat.le_of_lt hδPos)
      rw [Rat.one_mul] at hm; exact Rat.le_trans hm hδLe
    have hSubNN : 0 ≤ P.gWeight gF - (3 / 4) * T2.δ_sc := by
      have h := rat_add_le_right (-((3 / 4) * T2.δ_sc)) h34Le
      rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h
    have hSubLe : P.gWeight gF - (3 / 4) * T2.δ_sc ≤ P.gWeight gF := by
      have h := rat_add_le_left (P.gWeight gF) (rat_neg_nonpos h34NN)
      rwa [Rat.add_zero, ← Rat.sub_eq_add_neg] at h
    have h1 : ratSq (P.gWeight gF - (3 / 4) * T2.δ_sc) ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hSubNN, rat_abs_of_nn (Rat.le_of_lt hgwPos)]; exact hSubLe)
    exact Rat.le_trans hExactSoft h1
  unfold sglZMainSub
  fsteps_straight; refine wp_sgl_ld_st 14 st.pGrpFrob hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_gfrob g hm0 rfl hgltEff ?_; fsteps_straight
  refine wp_jnz_t (bne_iff_ne.mpr hLgFinE) ?_; fsteps_straight
  refine wp_jnz_f hLgLt0F ?_; fsteps_straight
  refine wp_sgl_ld_prob 7 ps.pRho hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_rho g0 hm0 rfl (hrhoL.symm ▸ hg0p) ?_; fsteps_straight
  refine wp_sgl_ld_st 18 st.pBetaTmp hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_loop_inv (ts := [.bool, .bool, f64, f64, i64])
    (fun (unif, zbox, sSq, _, j, ()) ml =>
      SglZLoop1Inv probPtr stPtr g0 g1 LgW ps pb P T2 gF st sb R unif zbox sSq j ml)
    (fun (_, _, _, _, j, ()) _ => g1.toNat - j.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      refine hJ1 _ mem ⟨Nat.le_refl _, Nat.le_of_lt hg01, fun h => absurd h (Nat.lt_irrefl _),
        rfl, sb.betaTmpWs, hbtL, hm0, fun _ => ?_⟩
      have h0v : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
      refine ⟨f64IsFinite_zero, by rw [h0v]; exact Rat.le_refl, fun _ => 0,
        fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (hg0' ▸ h2)) (Nat.lt_irrefl _), ?_, ?_, ?_⟩
      · rw [hg0', rangeSum_empty, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
        exact Rat.le_refl
      · rw [hg0', rangeSum_empty, Nat.sub_self, h0v, show ((0 : Nat) : Rat) = 0 from rfl,
          Rat.mul_zero, Rat.zero_mul, Rat.sub_self]
        exact Rat.le_refl
      · rw [hg0', rangeSum_empty, Nat.sub_self, h0v, show ((0 : Nat) : Rat) = 0 from rfl,
          Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
        exact Rat.le_refl)
    (fun J1 (unif, zbox, sSq, tHiSq, j, ()) ml hinv1 ih1 => ?_)
  clear hm0
  rcases hinv1 with ⟨hg0j, hjg1, hUnifF, hZboxT, btL, hbtLL, hmL, hSsqInv⟩
  subst hZboxT
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    let jF : Fin P.p := ⟨j.toNat, hjp⟩
    have hjrho : j.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjp
    have hjlo : j.toNat < pb.loWs.length := hloL.symm ▸ hjp
    have hjhi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjp
    have hCj := hCoord jF
    have hloG : pb.loWs[j.toNat]'hjlo = pb.loWs.getD jF.val 0#64 :=
      getElem_eq_getD pb.loWs 0#64 hjlo rfl
    have hhiG : pb.hiWs[j.toNat]'hjhi = pb.hiWs.getD jF.val 0#64 :=
      getElem_eq_getD pb.hiWs 0#64 hjhi rfl
    have hloFin := decodeLo_some_some (T2.hlo jF ▸ hCj.2.2.2.2.2.2.1)
    have hhiFin := decodeHi_some_some (T2.hhi jF ▸ hCj.2.2.2.2.2.2.2)
    have hzbJ := hZeroBox jF (hg0' ▸ hg0j) (hg1' ▸ hjLt)
    have hloFinE : (pb.loWs[j.toNat]'hjlo &&& 9218868437227405312#64) ≠ 9218868437227405312#64 :=
      (f64IsFinite_iff_expMask _).mp (hloG.symm ▸ hloFin.1)
    have hloGt0F : fcmpLeaf .gt .d (pb.loWs[j.toNat]'hjlo) 0#64 = false := by
      rw [hloG]; by_cases ht : fcmpLeaf .gt .d (pb.loWs.getD jF.val 0#64) 0#64 = true
      · exfalso; have h := (fcmpLeaf_gt_zero_iff hloFin.1).mp ht
        rw [hloFin.2] at h; exact Rat.not_lt.mpr hzbJ.1 h
      · exact Bool.eq_false_iff.mpr ht
    have hhiLt0F : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'hjhi) 0#64 = false := by
      rw [hhiG]; by_cases ht : fcmpLeaf .lt .d (pb.hiWs.getD jF.val 0#64) 0#64 = true
      · exfalso; have h := (fcmpLeaf_lt_zero_iff hhiFin.1).mp ht
        rw [hhiFin.2] at h; exact Rat.not_lt.mpr hzbJ.2 h
      · exact Bool.eq_false_iff.mpr ht
    fsteps_straight
    refine wp_join_same_eb (ts := [.bool]) (fun (unif', ()) => unif' = false)
      (fun Junif hJunif => by
        fsteps_straight; refine wp_sgl_ld_prob 7 ps.pRho hmL rfl (by decide) rfl ?_; fsteps_straight
        refine wp_sgl_ld_rho j hmL rfl hjrho ?_; fsteps_straight
        refine wp_jnz_split (fun _ => by fsteps_straight; exact hJunif (false, ()) rfl)
          (fun _ => ?_)
        fsteps_straight; refine wp_sgl_ld_prob 8 ps.pLo hmL rfl (by decide) rfl ?_; fsteps_straight
        refine wp_sgl_ld_lo j hmL rfl hjlo ?_; fsteps_straight
        refine wp_jnz_t (bne_iff_ne.mpr hloFinE) ?_; fsteps_straight; exact hJunif (false, ()) rfl)
      (fun _ (unif', ()) hunif'F => ?_)
    dsimp only [Blocks.get] at hunif'F ⊢; subst hunif'F; fsteps_straight
    refine wp_join_same_eb (ts := [.bool]) (fun (zbox', ()) => zbox' = true)
      (fun Jzb hJzb => by
        fsteps_straight; refine wp_sgl_ld_prob 8 ps.pLo hmL rfl (by decide) rfl ?_; fsteps_straight
        refine wp_sgl_ld_lo j hmL rfl hjlo ?_; fsteps_straight
        refine wp_jnz_f hloGt0F ?_; fsteps_straight
        refine wp_sgl_ld_prob 9 ps.pHi hmL rfl (by decide) rfl ?_; fsteps_straight
        refine wp_sgl_ld_hi j hmL rfl hjhi ?_; fsteps_straight
        refine wp_jnz_f hhiLt0F ?_; fsteps_straight; exact hJzb (true, ()) rfl)
      (fun _ (zbox', ()) hzbox'T => ?_)
    dsimp only [Blocks.get] at hzbox'T ⊢; subst hzbox'T; fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun (gj, ()) => fcmpLeaf .gt .d LgW 0#64 = true →
        f64IsFinite gj = true ∧ (f64ValRat gj - P.corr (fun c =>
          f64ValRat (sb.betaWs.getD c.val 0#64)) jF).abs ≤ T2.R.δ_dot + T2.R.δ_drift)
      (fun Jgj hJgj => by
        fsteps_straight; refine wp_jnz_split (fun _ => ?_) (fun hNg => ?_)
        · fsteps_straight
          refine wp_sgl_ld_prob 3 ps.pX hmL rfl (by decide) rfl ?_; fsteps_straight
          refine wp_sgl_ld_st 15 st.pR hmL rfl (by decide) rfl ?_; fsteps_straight
          refine dot_sgl_wp hDot rfl hmL hVal hjp hrL fun dotVal hD => ?_
          fsteps_straight; refine hJgj (dotVal, ()) fun _ => ?_
          have hdotPre := tier2_dot_precond_corr T2.R (j := jF) (Nat.le_of_lt (hg0' ▸ hg0p))
            hβ0Bd hr0Drift
          have ⟨hgjF, hgjDot⟩ := hD hr0Fin hdotPre.2.1
          refine ⟨hgjF, ?_⟩
          have ht := rat_abs_add_le
            (f64ValRat dotVal - dot (P.col jF) (fun i => f64ValRat (sb.rWs.getD i.val 0#64)))
            (dot (P.col jF) (fun i => f64ValRat (sb.rWs.getD i.val 0#64)) -
              P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) jF)
          have hSubEq : f64ValRat dotVal -
              dot (P.col jF) (fun i => f64ValRat (sb.rWs.getD i.val 0#64)) +
              (dot (P.col jF) (fun i => f64ValRat (sb.rWs.getD i.val 0#64)) -
                P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) jF) =
              f64ValRat dotVal - P.corr (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) jF := by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              ← Rat.add_assoc, Rat.add_assoc (f64ValRat dotVal), Rat.neg_add_cancel, Rat.add_zero]
          rw [hSubEq] at ht
          exact Rat.le_trans ht (rat_add_le_add (Rat.le_trans hgjDot hdotPre.2.2.2) hdotPre.2.2.1)
        · change fcmpLeaf .gt .d (sb.gfrobWs[g.toNat]'hgltEff) 0#64 = false at hNg
          fsteps_straight; refine hJgj (0#64, ()) fun hgt => ?_
          exact Bool.noConfusion ((hLgG ▸ hNg).symm.trans hgt))
      (fun _ (gj, ()) hgjSpec => ?_)
    dsimp only [Blocks.get]
    rw [show sb.gfrobWs[g.toNat]'hgltEff = LgW from hLgG]
    exact sglZ_loop1_post_gj_wp T2 hVal hbL hbtLL hg0' hg1' hg0j hjLt rfl
      hLgF hLgNN hLgLe hβ0Fin hβ0Bd hgjSpec hSsqInv hmL ih1
  · have hjEq : j.toNat = P.g1 gF := hg1' ▸ eq_of_le_of_not_ult hjg1 hGeB
    have hunifFalse : unif = false := hUnifF (hjEq.symm ▸ hg0'.symm ▸ P.hgPtrMono gF)
    subst hunifFalse
    rw [hjEq] at hSsqInv
    fsteps_straight
    rename_i sNorm hsNormRel htHiRel; revert r htHiRel; intro tHi htHiRel
    rw [show sb.gfrobWs[g.toNat]'hgltEff = LgW from hLgG]
    refine wp_join_same_eb (ts := [f64, f64]) (fun (sc, ts, ()) => sc = 0#64 ∧ ts = 0#64)
      (fun Jex hJex => by
        change wp Γ Q X (sglZMainExitEntrySub probPtr stPtr g gw LgW
          (pb.rhoWs[g0.toNat]'(hrhoL.symm ▸ hg0p)) false true sNorm tHi (Jex, ())) ml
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
    (hg0 : g0.toNat = P.g0 ⟨g.toNat, hg⟩) (_hg1 : g1.toNat = P.g1 ⟨g.toNat, hg⟩)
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
    (hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem)
    (hQBox : BoxP (∀ (md : BitVec 64) (b' r' bt' : List (BitVec 64)) (ml : Mem 64),
      b'.length = P.p → r'.length = P.n → bt'.length = P.p →
      SglMem probPtr stPtr ps pb st sb b' r' bt' R ml →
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
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1Eq : P.g1 gF = P.g0 gF + 1 := by
    have h := Nat.add_sub_of_le (Nat.le_of_lt hg01); rw [hsz1] at h; exact h.symm
  have hg0p : g0.toNat < P.p := hg0'.symm ▸ Nat.lt_of_lt_of_le hg01 (P.g1_le_p gF)
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hColX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let j0 : Fin P.p := ⟨g0.toNat, hg0p⟩
  have hcn20 : g0.toNat < sb.cn2Ws.length := hcn2L.symm ▸ hg0p
  have hb0 : g0.toNat < sb.betaWs.length := hbL.symm ▸ hg0p
  have hrho0 : g0.toNat < pb.rhoWs.length := hrhoL.symm ▸ hg0p
  have hlp0 : g0.toNat < pb.lpWs.length := hlpL.symm ▸ hg0p
  have hln0 : g0.toNat < pb.lnWs.length := hlnL.symm ▸ hg0p
  have hlo0 : g0.toNat < pb.loWs.length := hloL.symm ▸ hg0p
  have hhi0 : g0.toNat < pb.hiWs.length := hhiL.symm ▸ hg0p
  have hcn2G : sb.cn2Ws[g0.toNat]'hcn20 = sb.cn2Ws.getD j0.val 0#64 :=
    getElem_eq_getD sb.cn2Ws 0#64 hcn20 rfl
  have hbG : sb.betaWs[g0.toNat]'hb0 = sb.betaWs.getD j0.val 0#64 :=
    getElem_eq_getD sb.betaWs 0#64 hb0 rfl
  have hrhoG : pb.rhoWs[g0.toNat]'hrho0 = pb.rhoWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.rhoWs 0#64 hrho0 rfl
  have hlpG : pb.lpWs[g0.toNat]'hlp0 = pb.lpWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.lpWs 0#64 hlp0 rfl
  have hlnG : pb.lnWs[g0.toNat]'hln0 = pb.lnWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.lnWs 0#64 hln0 rfl
  have hloG : pb.loWs[g0.toNat]'hlo0 = pb.loWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.loWs 0#64 hlo0 rfl
  have hhiG : pb.hiWs[g0.toNat]'hhi0 = pb.hiWs.getD j0.val 0#64 :=
    getElem_eq_getD pb.hiWs 0#64 hhi0 rfl
  unfold sglZSingSub
  fsteps_straight; refine wp_sgl_ld_prob 3 ps.pX hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_st 9 st.pBeta hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_beta g0 hm0 rfl hb0 ?_; fsteps_straight
  refine wp_sgl_ld_st 12 st.pColNorm2 hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_cn2 g0 hm0 rfl hcn20 ?_; fsteps_straight
  refine wp_sgl_ld_prob 7 ps.pRho hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_rho g0 hm0 rfl hrho0 ?_; fsteps_straight
  rename_i haJRel; revert r haJRel; intro aJ haJRel; rw [hcn2G, hrhoG] at haJRel
  refine wp_sgl_ld_st 15 st.pR hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine dot_sgl_wp hDot rfl hm0 hVal hg0p hrL fun dotVal hDotRes => ?_; fsteps_straight
  rename_i lj2b hlj2bRel hcJRel; revert r hcJRel; intro cJ hcJRel
  refine wp_sgl_ld_prob 5 ps.pLamPos hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_lp g0 hm0 rfl hlp0 ?_; fsteps_straight
  rename_i hlpRel; revert r hlpRel; intro lpEff hlpRel
  refine wp_sgl_ld_prob 6 ps.pLamNeg hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_ln g0 hm0 rfl hln0 ?_; fsteps_straight
  rename_i hlnRel; revert r hlnRel; intro lnEff hlnRel
  refine wp_sgl_ld_prob 8 ps.pLo hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_lo g0 hm0 rfl hlo0 ?_; fsteps_straight
  refine wp_sgl_ld_prob 9 ps.pHi hm0 rfl (by decide) rfl ?_; fsteps_straight
  refine wp_sgl_ld_hi g0 hm0 rfl hhi0 ?_; fsteps_straight
  rw [hcn2G, hbG] at hlj2bRel; rw [hlpG] at hlpRel; rw [hlnG] at hlnRel
  have hdotPre := tier2_dot_precond_corr T2.R (j := j0) (Nat.le_of_lt j0.isLt) hβ0Bd
    (hg0.symm ▸ hr0Drift)
  have ⟨hdotF, hdotErr⟩ := hDotRes hr0Fin hdotPre.2.1
  have ⟨hGoodSing, hProx0, hZeroBox0, hSoftSing⟩ :=
    sglZ_sing_prox_inputs T2 hVal hKind hgwPos hgwF hgwV hs0 hsz1 hg0' hcn2 hβ0Fin hβ0Bd
      hr0Drift hβNear hIdentFp hdotPre.2.1 hdotF hdotErr haJRel hlj2bRel hcJRel hlpRel hlnRel
  refine wp_join_same_eb (ts := [f64]) (fun (nb, ()) => nb = 0#64)
    (fun Jprox hJprox => by
      rw [hloG, hhiG]
      exact sgl_prox_entry_wp fun (nb, ()) hProx =>
        hJprox (nb, ()) ((hProx hGoodSing).trans hProx0))
    (fun _ (nb, ()) hnb => ?_)
  dsimp only [Blocks.get] at hnb ⊢; subst hnb; fsteps_straight
  rename_i hdiffRel; revert r hdiffRel; intro diff hdiffRel; rw [hbG] at hdiffRel
  have hr0DriftJ0 : ∀ i : Fin P.n, (f64ValRat (sb.rWs.getD i.val 0#64) - P.res (fun c =>
      f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤ tier2DriftBound T2.R j0.val := fun i => by
    have h := hr0Drift i; rwa [show j0.val = P.g0 ⟨g.toNat, hg⟩ from hg0]
  have hAxpyStep := tier2_axpy_drift_step T2.R j0 hβ0Bd (hβ0Fin j0) rfl f64IsFinite_zero
    (by rw [f64ValRat_zero, show (0 : Rat).abs = 0 by decide]; exact T2.R.hMβ)
    hr0Fin hr0DriftJ0 (fun i => hColX i j0)
  have hdiffEq : diff = f64Sub 0#64 (sb.betaWs.getD j0.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan hdiffRel hAxpyStep.1
  have hdiffF : f64IsFinite diff = true := hdiffEq.symm ▸ hAxpyStep.2.1
  have hRangeIff : ∀ c : Fin P.p, (P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) ↔ c = j0 := fun c => by
    constructor
    · intro ⟨h1, h2⟩; apply Fin.ext
      rw [hg1Eq] at h2; rw [← hg0'] at h1 h2
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
    · intro h; subst h; dsimp only [j0]; rw [hg0']; exact ⟨Nat.le_refl _, hg01⟩
  have hSingLg : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ P.colSq j0 := by
    unfold rangeSum; rw [← finSum_ite_eq j0 (P.colSq j0)]
    exact finSum_le fun k => by
      by_cases hk : k = j0
      · subst hk; simp only [(hRangeIff j0).mpr rfl, ↓reduceIte]; exact Rat.le_refl
      · have hnot : ¬(P.g0 gF ≤ k.val ∧ k.val < P.g1 gF) := fun h => hk ((hRangeIff k).mp h)
        simp only [hk, hnot, ↓reduceIte]; exact Rat.le_refl
  have hDesc := t2_sgl_inactive_zero_descent P gF hSingLg hKind hgwPos hs0NB hSoftSing
  have hBoxNext : P.BoxFeas (setCoord (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) j0 0) :=
    fun c => by
      unfold setCoord; by_cases hc : c = j0
      · subst hc; simp only [↓reduceIte]; rw [T2.hlo j0, T2.hhi j0]; exact hZeroBox0
      · simp only [hc, ↓reduceIte]; exact hBox0 c
  refine wp_join0
    (fun ml' => ∃ b' r' : List (BitVec 64), b'.length = P.p ∧ r'.length = P.n ∧
      SglMem probPtr stPtr ps pb st sb b' r' sb.betaTmpWs R ml' ∧
      let β' : RVec P.p := fun c => f64ValRat (b'.getD c.val 0#64)
      (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
        b'.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
      (∀ c : Fin P.p, f64IsFinite (b'.getD c.val 0#64) = true) ∧ P.BoxFeas β' ∧
      (∀ i : Fin P.n, f64IsFinite (r'.getD i.val 0#64) = true) ∧
      (∀ i : Fin P.n, (f64ValRat (r'.getD i.val 0#64) - P.res β' i).abs ≤
        tier2DriftBound T2.R (P.g1 gF)) ∧
      (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = 0) ∧
      (∃ s' : Fin P.effNg → Rat, P.NormBounds β' s' ∧ (∀ g', g' ≠ gF → s' g' = sInit g') ∧
        P.unifiedObj β' s' ≤ P.unifiedObj (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) sInit))
    (fun _ ml' ⟨b', r', hb', hr', hm', h1, h2, h3, h4, h5, h6, h7⟩ => by
      fsteps_straight
      exact hQBox.unbox _ b' r' sb.betaTmpWs ml' hb' hr' hbtL hm' h1 h2 h3 h4 h5 h6 h7)
    (fun J0 hJ0 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hdT => ?_) (fun hdF => ?_)
  · dsimp only [Arg.val] at hdT
    have hdiffNZ : f64ValRat diff ≠ 0 := fun h0 => by
      have hc := (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mp hdT
      rw [f64ValRat_zero] at hc; exact hc h0
    fsteps_straight; refine wp_sgl_ld_st 9 st.pBeta hm0 rfl (by decide) rfl ?_; fsteps_straight
    refine wp_sgl_st_beta g0 hm0 rfl hb0 fun m1 hm1 => ?_; fsteps_straight
    refine wp_sgl_ld_st 15 st.pR hm1 rfl (by decide) rfl ?_; fsteps_straight
    refine axpy_sgl_wp hAxpy rfl hm1 hVal hg0p hrL fun r' m2 hr' hm2 hFma => ?_; fsteps_straight
    let pk := sb.betaWs.set j0.val 0#64
    have hβ'Eq : (fun c : Fin P.p => f64ValRat (pk.getD c.val 0#64)) =
        P.setBlock gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) (fun _ => 0) := by
      funext c; dsimp only [pk]; unfold UnifiedProb.setBlock; by_cases hc : c = j0
      · subst hc; have hIn := (hRangeIff j0).mpr rfl
        simp only [hIn.1, hIn.2, and_self, ↓reduceIte]
        rw [getD_set_self sb.betaWs j0.val 0#64 0#64 hb0, f64ValRat_zero]
      · have hnot : ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) := fun h => hc ((hRangeIff c).mp h)
        have hne : c.val ≠ j0.val := fun h => hc (Fin.ext h)
        simp only [hnot, ↓reduceIte]; rw [getD_set_ne sb.betaWs j0.val c.val 0#64 0#64 hne]
    have hSetEq : P.setBlock gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) (fun _ => 0) =
        setCoord (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) j0 0 := by
      funext c; unfold UnifiedProb.setBlock setCoord; by_cases hc : c = j0
      · subst hc; have hIn := (hRangeIff j0).mpr rfl
        simp only [hIn.1, hIn.2, and_self, ↓reduceIte]
      · have hnot : ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) := fun h => hc ((hRangeIff c).mp h)
        simp only [hc, hnot, ↓reduceIte]
    have hr'All : ∀ i : Fin P.n, f64IsFinite (r'.getD i.val 0#64) = true ∧
        (f64ValRat (r'.getD i.val 0#64) - P.res (fun c => f64ValRat (pk.getD c.val 0#64)) i).abs ≤
          tier2DriftBound T2.R (P.g1 gF) := by
      intro i
      have hfma := hFma i (by dsimp only [Arg.val]; rwa [f64IsFinite_fneg]) (hr0Fin i)
      have hd := hAxpyStep.2.2.2 i; rw [← hdiffEq, f64ValRat_zero] at hd
      simp only [hdiffNZ, ↓reduceIte] at hd
      rw [hβ'Eq, hSetEq, hfma, hg1Eq, ← hg0']; exact hd
    refine hJ0 m2 ⟨pk, r', (List.length_set).trans hbL, hr', hm2, ?_, ?_,
      hβ'Eq.symm ▸ hSetEq.symm ▸ hBoxNext, fun i => (hr'All i).1, fun i => (hr'All i).2, ?_,
      ⟨P.setNorm sInit gF 0, hβ'Eq.symm ▸ hDesc.1, hDesc.2.1, hβ'Eq.symm ▸ hDesc.2.2⟩⟩
    · intro c hc
      have hne : c.val ≠ j0.val := fun h => hc ((hRangeIff c).mpr (Fin.ext h))
      rw [getD_set_ne sb.betaWs j0.val c.val 0#64 0#64 hne]
    · intro c; by_cases hcj : c.val = j0.val
      · rw [hcj, getD_set_self sb.betaWs j0.val 0#64 0#64 hb0]; exact f64IsFinite_zero
      · rw [getD_set_ne sb.betaWs j0.val c.val 0#64 0#64 hcj]; exact hβ0Fin c
    · intro j hj0 hj1
      change (fun c : Fin P.p => f64ValRat (pk.getD c.val 0#64)) j = 0
      rw [hβ'Eq]; unfold UnifiedProb.setBlock; simp [hj0, hj1]
  · change fcmpLeaf .ne .d diff 0#64 = false at hdF
    have hdiffZ : f64ValRat diff = 0 := by
      by_cases hz : f64ValRat diff = 0; · exact hz
      · exfalso
        have hc := (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mpr
          (by rw [f64ValRat_zero]; exact hz)
        rw [hc] at hdF; cases hdF
    have holdZ : f64ValRat (sb.betaWs.getD j0.val 0#64) = 0 := by
      have h := hAxpyStep.2.2.1.mp (hdiffEq ▸ hdiffZ); rw [f64ValRat_zero] at h; exact h.symm
    have hβ'Eq : (fun c : Fin P.p => f64ValRat (sb.betaWs.getD c.val 0#64)) =
        setCoord (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) j0 0 := by
      funext c; unfold setCoord; by_cases hc : c = j0
      · rw [hc]; simp only [↓reduceIte]; exact holdZ
      · simp only [hc, ↓reduceIte]
    have hr'D : ∀ i : Fin P.n, (f64ValRat (sb.rWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤ tier2DriftBound T2.R (P.g1 gF) := by
      intro i; have hd := hAxpyStep.2.2.2 i; rw [← hdiffEq, f64ValRat_zero] at hd
      simp only [hdiffZ, ↓reduceIte] at hd; rw [hβ'Eq, hg1Eq, ← hg0']; exact hd.2
    fsteps_straight
    refine hJ0 mem ⟨sb.betaWs, sb.rWs, hbL, hrL, hm0, fun _ _ => rfl, hβ0Fin, hBox0, hr0Fin, hr'D,
      ?_, ⟨sInit, hs0NB, fun _ _ => rfl, Rat.le_refl⟩⟩
    intro j hj0 hj1; rw [(hRangeIff j).mp ⟨hj0, hj1⟩]; exact holdZ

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
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hQBox : BoxP _ := ⟨fun md b' r' bt' ml hb' hr' hbt' hm' h1 h2 h3 h4 h5 h6 h7 =>
    hQ md { sb with betaWs := b', rWs := r', betaTmpWs := bt' } ml rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨hb', hthL, hscL, hcn2L, hcnhL, hgfL, hr', hw2nL, hbpL, hbt', hrtL⟩ hm' h1 h2 h3 h4 h5 h6 h7⟩
  clear hQ
  have hβ0Bd : ∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ T2.R.M_β :=
    boxFeas_abs_le_Mβ T2 hBox0
  have hβNear := t2_near_of_obj_le_ident T2 hBox0 hs0NB hObj0
  have hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem := hm
  clear hm
  fsteps_straight
  refine wp_sgl_ld_prob 0 ps.n hm0 (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_bwen_grp_start hm0 hVal hg fun _ g0 hg0 => ?_; fsteps_straight
  refine wp_bwen_grp_end hm0 hVal hg fun _ g1 hg1 => ?_; fsteps_straight
  refine wp_bwen_grp_weight hm0 hVal hg fun _ gw hgwF hgwV _ => ?_; fsteps_straight
  have hgwNe0 : fcmpLeaf .eq .d gw 0#64 = false := by
    by_cases ht : fcmpLeaf .eq .d gw 0#64 = true
    · exfalso; have h := (fcmpLeaf_eq_rat_eq hgwF f64IsFinite_zero).mp ht
      rw [hgwV, f64ValRat_zero] at h; exact Rat.ne_of_gt hgwPos h
    · exact Bool.eq_false_iff.mpr ht
  refine wp_jnz_f hgwNe0 ?_; fsteps_straight
  refine wp_jnz_split (fun hsub1B => ?_) (fun hsubNeB => ?_)
  · have hsub1 : (g1 - g0) = 1#64 := beq_iff_eq.mp hsub1B
    have hsz1 : P.g1 gF - P.g0 gF = 1 := by
      have h := BitVec.toNat_sub_of_le (hg0.symm ▸ hg1.symm ▸ Nat.le_of_lt hg01)
      rw [hsub1] at h; rw [← hg0, ← hg1]; exact h.symm
    exact sglZ_singleton_wp T2 hDot hAxpy hVal hbL hrL hbtL hcn2L hg0 hg1 hKind hgwPos hgwF hgwV
      hs0 hcn2 hβ0Fin hβ0Bd hBox0 hs0NB hr0Fin hr0Drift hβNear hIdentFp hsz1 hm0 hQBox
  · have hsubNe : (g1 - g0) ≠ 1#64 := beq_eq_false_iff_ne.mp hsubNeB
    have hsz2 : 2 ≤ P.g1 gF - P.g0 gF := by
      by_cases h1 : g1.toNat - g0.toNat = 1
      · exfalso
        have h := BitVec.toNat_sub_of_le (hg0.symm ▸ hg1.symm ▸ Nat.le_of_lt hg01)
        exact hsubNe (BitVec.eq_of_toNat_eq (by rw [h, h1]; rfl))
      · rw [← hg0, ← hg1]
        exact Nat.succ_le_of_lt
          (Nat.lt_of_le_of_ne (Nat.sub_pos_of_lt (hg0.symm ▸ hg1.symm ▸ hg01)) (Ne.symm h1))
    exact sglZ_main_wp T2 hDot hAxpy hVal hbL hrL hbtL hgfL hg0 hg1 hKind hgwPos hgwF hgwV
      hs0 hgfrob hβ0Fin hβ0Bd hBox0 hs0NB hr0Fin hr0Drift hβNear hIdentFp hsz2 hm0 hQBox

#assert_std3 bwen_vsolv_update_group_sgl_zero_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2SglIdentWp
