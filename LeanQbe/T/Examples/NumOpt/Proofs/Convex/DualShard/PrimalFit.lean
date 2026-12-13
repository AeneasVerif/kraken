/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.PrimalFit`: Verified WP Proof for `bwen_ds_primal_fit_hi` (`<= std3`)

Verifies `bwen_ds_primal_fit_hi` (`bwen_dual_shard.h`) with `0` `sorry` and `0` `maxHeartbeats`
overrides:
1. Loop 1 (`bwen_ds_validate_col_meta`): checks per-column metadata + `beta[j]` box-feasibility.
2. Loop 2 (`r_hat[i] = y[i]`, `abs_hat[i] = |y[i]|`).
3. Loop 3 (`dsPfResSub`): sparse column-wise `v4f64` + scalar tail Rump residual accumulation.
4. Tail (`dsPfFitSub`): outward-rounded Rump upper bound `0.5 * ||y - X * beta||_2^2 <= fit_hi`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.PrimalFit

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Helpers & Memory Packaging -/

private abbrev DsPfMem (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs rWs aWs : List (BitVec 64)) (out : BwenDsOutStruct)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
  array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi,
    out.tmp_lo, out.tmp_hi, out.inv_1mc_hi, out.ct_hi, out.eta_n,
    out.partial_conj_hi, out.partial_reg_hi, out.pS4, out.pA2_4,
    out.pCacheVlo, out.pCacheVhi, out.pCacheCn, out.pScreenOut,
    out.screenBase, out.certified, out.screenedCount, out.errCode] ⋆ R

private theorem dsPfMem_split_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out R m) :
    (cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
          array64 (outPtr + 48#64)
            [out.inv_1mc_hi, out.ct_hi, out.eta_n, out.partial_conj_hi,
             out.partial_reg_hi, out.pS4, out.pA2_4, out.pCacheVlo, out.pCacheVhi,
             out.pCacheCn, out.pScreenOut, out.screenBase, out.certified,
             out.screenedCount, out.errCode] ⋆ R))) m := by
  have h1 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆
      array64 aPtr aWs ⋆ BwenDsOutMem outPtr out ⋆ R) m := by
    unfold DsPfMem at hm
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
    exact sep_cast hm (by ac_rfl)
  rw [bwenDsOutMem_split_tmp] at h1
  exact sep_cast h1 (by ac_rfl)

private theorem dsPfMem_join_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out : BwenDsOutStruct}
    {lo' hi' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
          array64 (outPtr + 48#64)
            [out.inv_1mc_hi, out.ct_hi, out.eta_n, out.partial_conj_hi,
             out.partial_reg_hi, out.pS4, out.pA2_4, out.pCacheVlo, out.pCacheVhi,
             out.pCacheCn, out.pScreenOut, out.screenBase, out.certified,
             out.screenedCount, out.errCode] ⋆ R))) m) :
    DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
      { out with tmp_lo := lo', tmp_hi := hi' } R m := by
  have h1 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆
      array64 aPtr aWs ⋆ BwenDsOutMem outPtr { out with tmp_lo := lo', tmp_hi := hi' } ⋆ R) m := by
    rw [bwenDsOutMem_split_tmp]; exact sep_cast hm (by ac_rfl)
  unfold DsPfMem
  dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
    BwenDsOutStruct.toWords] at h1
  exact sep_cast h1 (by ac_rfl)

private theorem dsPf_view_r_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 work2nPtr rWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 aPtr aWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩⟩

private theorem dsPf_view_a_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 aPtr aWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by ac_rfl)⟩⟩

private theorem lane_splatV4 (x : BitVec 64) (l : Fin 4) :
    lane 2 (((x, x), (x, x)) : Val (Ty.vec 2 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hl => omega

private theorem primalResColInnerInv_stepVec4 {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {xjWs rW aW : List (BitVec 64)} {bBit : BitVec 64}
    {vbj vp vr' va' : Val (Ty.vec 2 f64)}
    (hj : j < P.p) (hk : k + 4 ≤ P.n) (hxjL : xjWs.length = P.n)
    (hCol : PrimalResColInnerInv P β j nnz k rW aW)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hvbj : ∀ l : Fin 4, lane 2 vbj l.val = bBit)
    (hpRel : vecFloatRel2 UnpackedFloat.mul 2
      (vecF64OfList 2 ((xjWs.drop k).take 4)) vbj vp)
    (hrRel : vecFloatRel2 UnpackedFloat.sub 2
      (vecF64OfList 2 ((rW.drop k).take 4)) vp vr')
    (haRel : vecFloatRel2 UnpackedFloat.add 2
      (vecF64OfList 2 ((aW.drop k).take 4))
      (vecF64Map (· &&& 0x7FFFFFFFFFFFFFFF#64) 2 vp) va') :
    PrimalResColInnerInv P β j nnz (k + 4)
      (rW.take k ++ vecF64ToList 2 vr' ++ rW.drop (k + 4))
      (aW.take k ++ vecF64ToList 2 va' ++ aW.drop (k + 4)) := by
  rcases hCol with ⟨hrL, haL, hrows⟩
  have hkle : k ≤ P.n := by omega
  have hNewR : (rW.take k ++ vecF64ToList 2 vr' ++ rW.drop (k + 4)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, hrL, Nat.min_eq_left hkle]; omega
  have hNewA : (aW.take k ++ vecF64ToList 2 va' ++ aW.drop (k + 4)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, haL, Nat.min_eq_left hkle]; omega
  refine ⟨hNewR, hNewA, fun idx => ?_⟩
  rw [array64_splice_vecF64_getD (d := 2) (by omega) (by omega),
    array64_splice_vecF64_getD (d := 2) (by omega) (by omega)]
  by_cases hmid : k ≤ idx.val ∧ idx.val < k + 4
  · simp only [hmid, and_self, ↓reduceIte]
    let l : Fin 4 := ⟨idx.val - k, by omega⟩
    have hidxEq : k + l.val = idx.val := by dsimp [l]; omega
    have hprev := hrows idx
    have hnot : ¬(idx.val < k) := by omega
    simp only [hnot, ↓reduceIte] at hprev
    have hp := vecFloatRel2_lane UnpackedFloat.mul 2 _ vbj vp hpRel l.val
    have hr := vecFloatRel2_lane UnpackedFloat.sub 2 _ vp vr' hrRel l.val
    have ha := vecFloatRel2_lane UnpackedFloat.add 2 _ _ va' haRel l.val
    rw [lane_vecF64OfList_slice (d := 2) (by omega) l.isLt, hvbj l, hidxEq] at hp
    rw [lane_vecF64OfList_slice (d := 2) (by omega) l.isLt, hidxEq] at hr
    rw [lane_vecF64OfList_slice (d := 2) (by omega) l.isLt, vecF64Map_lane, hidxEq] at ha
    have hstep := primalResRowState_step hprev hp hr ha
    have hxEq : xjWs.getD idx.val 0#64 = xjWs[idx.val]'(by omega) :=
      (getElem_eq_getD xjWs 0#64 (by omega) rfl).symm
    rw [hxEq, hxjGet idx.val idx.isLt, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj,
      show P.y idx - (rangeSum 0 j (fun c => P.X idx c * β c) + P.X idx ⟨j, hj⟩ * β ⟨j, hj⟩) =
        P.y idx - rangeSum 0 j (fun c => P.X idx c * β c) - P.X idx ⟨j, hj⟩ * β ⟨j, hj⟩ by grind]
    exact hstep
  · simp only [hmid, ↓reduceIte]
    have hprev := hrows idx
    by_cases hlt : idx.val < k
    · have hlt4 : idx.val < k + 4 := by omega
      simp only [hlt, hlt4, ↓reduceIte] at hprev ⊢; exact hprev
    · have hnot4 : ¬(idx.val < k + 4) := by omega
      simp only [hlt, hnot4, ↓reduceIte] at hprev ⊢; exact hprev

private theorem normSq_eq_of_dim {n m : Nat} (heq : n = m) {f : RVec n} {g : RVec m}
    (hfg : ∀ i : Nat, (hn : i < n) → (hm : i < m) → f ⟨i, hn⟩ = g ⟨i, hm⟩) :
    normSq f = normSq g := by
  subst heq
  unfold normSq
  refine finSum_congr fun i => ?_
  rw [hfg i.val i.isLt i.isLt]

private theorem dsPf_normSq_dim {n n' : Nat} (heq : n' = n) (ws : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (ws.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (ws.getD i.val 0#64)) := by
  subst heq; rfl

/-! ## 2. Sub-Expression Splits for `bwen_ds_primal_fit_hi` -/

private c0_subexpr! dsPfResSub from bwen_ds_primal_fit_hi_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! dsPfFitSub from bwen_ds_primal_fit_hi_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! dsPfFitJoinSub from dsPfFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   after_call "iv_dot_and_norm_f64", to_jnz, jnzT]

private c0_subexpr! dsPfFitZSub from dsPfFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   after_call "iv_dot_and_norm_f64", to_jnz, jnzT, to_group, entry, to_jnz, jnzT]

private c0_subexpr! dsPfFitNzSub from dsPfFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   after_call "iv_dot_and_norm_f64", to_jnz, jnzT, to_group, entry, to_jnz, jnzF]

/-! ## 3. Rump Fit-Term Tail WP (`dsPfFitSub`) -/

private theorem dsPfMem_of_out {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenDsOutStruct} {R Rfit : Mem 64 → Prop} {m : Mem 64}
    (hRfit : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R) = Rfit)
    (hm : (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
        outS.tmp_lo, outS.tmp_hi, outS.inv_1mc_hi, outS.ct_hi, outS.eta_n,
        outS.partial_conj_hi, outS.partial_reg_hi, outS.pS4, outS.pA2_4,
        outS.pCacheVlo, outS.pCacheVhi, outS.pCacheCn, outS.pScreenOut,
        outS.screenBase, outS.certified, outS.screenedCount, outS.errCode] ⋆ Rfit) m) :
    DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m := by
  rw [← hRfit] at hm
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  dsimp only [DsPfMem]; exact sep_cast hm (by ac_rfl)

private theorem ds_pf_fit_nz_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {Jr2 : Cont [f64]}
    {probPtr betaPtr work2nPtr aPtr outPtr nnz nf eta_n inv_1mc_hi r2Raw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 out1 : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hn1 : 1 ≤ ps.n.toNat) (hn58 : ps.n.toNat < 2 ^ 58)
    (hnnzPos : 1 ≤ nnz.toNat) (hnnzMax : nnz.toNat + 1 < 2 ^ 51)
    (hnnzLe52 : nnz.toNat + 1 < 2 ^ 53)
    (hnfExact : nf = f64OfInt (ps.n.toNat : Int) ∧ f64ValRat nf = (ps.n.toNat : Rat))
    (haL3 : aWs3.length = ps.n.toNat)
    (hBothFin : ∀ i : Fin ps.n.toNat,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true)
    (hNormCtx : PuNormCtx ps.n.toNat eta_n inv_1mc_hi)
    (hR2Bd : ∃ d c_eta, d ≤ ps.n.toNat ∧
      c_eta ≤ (ps.n.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq (fun i : Fin ps.n.toNat => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (rWs3.getD i.val 0#64)) +
        c_eta * eta64)
    (hOutFull : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64)) P.p nnz.toNat rWs3 aWs3)
    (hme1 : DsOutMetaEq out1 out0)
    (hm41 : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4)
    (hFail0 : ∀ (outE : BwenDsOutStruct) (mE : Mem 64),
      DsOutMetaEq outE out0 →
      DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outE R mE →
      Q (ivPInfBits, ()) mE)
    (hJr2 : ∀ (r2_hi : BitVec 64) (mJoin : Mem 64),
      (f64IsFinite r2_hi = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
          normSq (P.res β) ≤ f64ValRat r2_hi) ∧
      (∃ outJ : BwenDsOutStruct, DsOutMetaEq outJ out0 ∧
        DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin) →
      Jr2 (r2_hi, ()) mJoin) :
    wp Γ Q X (dsPfFitNzSub outPtr ps.n aPtr nnz nf eta_n inv_1mc_hi r2Raw (Jr2, ())) m4 := by
  unfold dsPfFitNzSub
  let rVec : RVec ps.n.toNat := fun i => f64ValRat (rWs3.getD i.val 0#64)
  let aVec : RVec ps.n.toNat := fun i => f64ValRat (aWs3.getD i.val 0#64)
  have hm41u := hm41; dsimp only [DsPfMem] at hm41u
  sym =>
    fcall hAddHi; rename_i sumR hsumR
    fcall hMulHi; rename_i r2Base hr2Base
    fsteps
    fcall hMulHi; rename_i kuHi hkuHi
    fsteps
    fcall hMulHi; rename_i twoKuHi h2kuHi
    fcall hSubLo; rename_i denomLo hdenLo
    fsteps_nogrp
    fstep
    ftactic =>
      have hNonfin4 : J () m4 := by
        apply hJ () m4; sym => fsteps; tactic =>
          refine hFail0 { out1 with errCode := bwenErrPrimalNonfin } _ hme1 ?_
          dsimp only [DsPfMem, bwenErrPrimalNonfin]; framecalc
      clear hJ
      sym =>
        fsteps_nogrp
        fcall hDivHi; rename_i coeffHi hcoeffHi
        fsteps_nogrp
        fcall hMulHi; rename_i etaTermHi hetaTermHi
        fsteps_nogrp
        ftactic =>
          have hdenF : f64IsFinite denomLo = true :=
            (f64IsFinite_iff_expMask denomLo).mpr (by assumption)
          have hdenPos : 0 < f64ValRat denomLo :=
            (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
          have hCoeffs : PrimalRumpCoeffs nnz.toNat coeffHi etaTermHi := by
            obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
            obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
            obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
            have hkfExact := uitofp64_exact_lt_2_53 (nnz.toNat + 1) (by omega)
            have hnnzExact := uitofp64_exact_lt_2_53 nnz.toNat (by omega)
            change f64ValRat denomLo ≤
              f64ValRat 0x3FF0000000000000#64 - f64ValRat twoKuHi at hdenLe
            change f64ValRat 0x4000000000000000#64 * f64ValRat kuHi ≤
              f64ValRat twoKuHi at h2kuLe
            rw [f64ValRat_one] at hdenLe; rw [f64ValRat_two] at h2kuLe
            change f64ValRat (f64OfInt ((nnz.toNat + 1 : Nat) : Int)) *
              f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat kuHi at hkuLe
            rw [hkfExact.2, f64ValRat_u64] at hkuLe
            intro _
            refine ⟨kuHi, twoKuHi, denomLo, hdenPos, hkuLe, h2kuLe, hdenLe,
              fun hcF => (hcoeffHi hcF).2.2.2, fun heF => ?_⟩
            have heLe := (hetaTermHi heF).2.2
            change f64ValRat (f64OfInt (nnz.toNat : Int)) *
              f64ValRat 1#64 ≤ f64ValRat etaTermHi at heLe
            rw [hnnzExact.2, f64ValRat_ivEta] at heLe
            exact heLe
          refine head_wp_call
            (vs := (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
            (hDotNorm _ m4 _ X ⟨aWs3, aWs3, out1.tmp_lo, out1.tmp_hi, _,
              dsPfMem_split_tmp hm41, fun _ hmR => dsPf_view_a_a hmR,
              haL3, haL3, hn58, fun ok2 s2 a2Raw m5 hmDot2 hok2 => ?_⟩)
          let out2 : BwenDsOutStruct := { out1 with tmp_lo := s2, tmp_hi := a2Raw }
          have hme2 : DsOutMetaEq out2 out0 := hme1
          have hm5 : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb
              betaWs rWs3 aWs3 out2 R m5 := dsPfMem_join_tmp hmDot2
          clear hmDot2 hm41 hm41u
          have hm5u := hm5; dsimp only [DsPfMem] at hm5u
          cases ok2
          · sym =>
              fsteps
              tactic =>
                refine hFail0 { out2 with errCode := bwenErrPrimalNonfin } _ hme2 ?_
                dsimp only [DsPfMem, out2, bwenErrPrimalNonfin]; framecalc
          obtain ⟨_, _, _, _, _, hA2Bd⟩ := hok2 rfl
          sym =>
            fsteps
            fcall hAddHi; rename_i sumA hsumA
            fsteps
            fcall hMulHi; rename_i a2Hi ha2Hi
            fsteps
            fcall hSqrtHi; rename_i rNormHi hrNormHi
            fsteps
            fcall hSqrtHi; rename_i aNormHi haNormHi
            fsteps
            fcall hMulHi; rename_i caNorm hcaNorm
            fsteps
            fcall hSqrtHi; rename_i sqrtNHi hsqrtNHi
            fsteps
            fcall hMulHi; rename_i snEta hsnEta
            fsteps
            fcall hAddHi; rename_i errNormHi herrNormHi
            fsteps
            fcall hMulHi; rename_i rErr hrErr
            fsteps
            fcall hMulHi; rename_i crossHi hcrossHi
            fsteps
            fcall hMulHi; rename_i err2Hi herr2Hi
            fsteps
            fcall hAddHi; rename_i ceSum hceSum
            fsteps
            fcall hAddHi; rename_i r2Fin hr2Fin
            fsteps
            tactic =>
              refine ⟨fun hr2FinF P hVal => ?_, out2, hme2, hm5⟩
              obtain ⟨hr2BaseF, hceF, hTotLe⟩ := hr2Fin hr2FinF
              obtain ⟨hcrossF, herr2F, hceLe⟩ := hceSum hceF
              obtain ⟨herrNormF, _, herr2Le⟩ := herr2Hi herr2F
              obtain ⟨_, hrErrF, hcrossLe⟩ := hcrossHi hcrossF
              obtain ⟨hrNormF, _, hrErrLe⟩ := hrErr hrErrF
              obtain ⟨hcaF, hsnF, herrNormLe⟩ := herrNormHi herrNormF
              obtain ⟨hcoeffF, haNormF, hcaLe⟩ := hcaNorm hcaF
              obtain ⟨hsqrtNF, hetaTermF, hsnLe⟩ := hsnEta hsnF
              obtain ⟨_, _, hrNorm0, hrNormSq⟩ := hrNormHi hrNormF
              obtain ⟨ha2HiF, _, haNorm0, haNormSq⟩ := haNormHi haNormF
              obtain ⟨_, _, hsqrtN0, hsqrtNSq⟩ := hsqrtNHi hsqrtNF
              obtain ⟨_, hsumRF, hr2BaseMul⟩ := hr2Base hr2BaseF
              obtain ⟨_, _, hsumRLe⟩ := hsumR hsumRF
              obtain ⟨_, hsumAF, ha2HiMul⟩ := ha2Hi ha2HiF
              obtain ⟨_, _, hsumALe⟩ := hsumA hsumAF
              have hr2BaseBd := pu_normSq_le hNormCtx hR2Bd hsumRLe hr2BaseMul
              have ha2HiBd := pu_normSq_le hNormCtx hA2Bd hsumALe ha2HiMul
              have hPn : ps.n.toNat = P.n := hVal.1
              have hOutP := hOutFull P hVal
              have hRowAll : ∀ i : Fin ps.n.toNat,
                  0 ≤ aVec i ∧ 0 ≤ f64ValRat coeffHi ∧ 0 ≤ f64ValRat etaTermHi ∧
                  (P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) ⟨i.val, by omega⟩).abs ≤
                    (rVec i).abs + (f64ValRat coeffHi * aVec i + f64ValRat etaTermHi) := fun i => by
                let iP : Fin P.n := ⟨i.val, by omega⟩
                have h := primalResRowState_rump_vec_err hnnzPos hnnzMax
                  (primalResRowState_at_full hOutP iP) hCoeffs
                  (hBothFin i).1 (hBothFin i).2 hcoeffF hetaTermF
                exact h
              have h0i : Fin ps.n.toNat := ⟨0, hn1⟩
              have hc0 := (hRowAll h0i).2.1
              have ht0 := (hRowAll h0i).2.2.1
              have hsqrtNSq' : (ps.n.toNat : Rat) ≤ ratSq (f64ValRat sqrtNHi) := by
                rwa [hnfExact.2] at hsqrtNSq
              have hcross2 : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤
                  f64ValRat crossHi := by
                change f64ValRat 0x4000000000000000#64 * f64ValRat rErr ≤
                  f64ValRat crossHi at hcrossLe
                rw [f64ValRat_two] at hcrossLe; grind
              have hResEq : normSq (P.res (fun c => f64ValRat (betaWs.getD c.val 0#64))) =
                  normSq (fun i : Fin ps.n.toNat =>
                    P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) ⟨i.val, by omega⟩) :=
                normSq_eq_of_dim hPn.symm (fun _ _ _ => rfl)
              have hbd := primalFit_vec_bound hr2BaseBd ha2HiBd hc0 ht0
                (fun i => ⟨(hRowAll i).1, (hRowAll i).2.2.2⟩)
                hrNorm0 hrNormSq haNorm0 haNormSq hsqrtN0 hsqrtNSq'
                (by grind) hcross2 (by unfold ratSq; exact herr2Le)
                (Rat.le_trans ((Rat.add_le_add_left (c := f64ValRat r2Base)).mpr hceLe) hTotLe)
              rw [hResEq]; rwa [rangeSum_full] at hbd

private theorem ds_pf_fit_z_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {Jr2 : Cont [f64]}
    {probPtr betaPtr work2nPtr aPtr outPtr etaN inv1mcHi r2Raw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 out1 : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hnLt64 : ps.n.toNat < 2 ^ 64)
    (hrL3 : rWs3.length = ps.n.toNat)
    (hBothFin : ∀ i : Fin ps.n.toNat,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true)
    (hNormCtx : PuNormCtx ps.n.toNat etaN inv1mcHi)
    (hR2Bd : ∃ d c_eta, d ≤ ps.n.toNat ∧
      c_eta ≤ (ps.n.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq (fun i : Fin ps.n.toNat => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (rWs3.getD i.val 0#64)) +
        c_eta * eta64)
    (hOutFull : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64)) P.p 0 rWs3 aWs3)
    (hme1 : DsOutMetaEq out1 out0)
    (hm41 : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4)
    (hJr2 : ∀ (r2_hi : BitVec 64) (mJoin : Mem 64),
      (f64IsFinite r2_hi = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
          normSq (P.res β) ≤ f64ValRat r2_hi) ∧
      (∃ outJ : BwenDsOutStruct, DsOutMetaEq outJ out0 ∧
        DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin) →
      Jr2 (r2_hi, ()) mJoin) :
    wp Γ Q X (dsPfFitZSub work2nPtr ps.n etaN inv1mcHi r2Raw (Jr2, ())) m4 := by
  unfold dsPfFitZSub
  let rVec : RVec ps.n.toNat := fun i => f64ValRat (rWs3.getD i.val 0#64)
  have hmR : (array64 work2nPtr rWs3 ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 aPtr aWs3 ⋆
        BwenDsOutMem outPtr out1 ⋆ R)) m4 := by
    unfold DsPfMem at hm41
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
    exact sep_cast hm41 (by ac_rfl)
  clear hm41
  generalize hRz : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 aPtr aWs3 ⋆
      BwenDsOutMem outPtr out1 ⋆ R) = Rz at hmR
  refine wp_join_same_eb (ts := [.bool])
    (fun xs => xs.1 = true → ∀ i : Fin ps.n.toNat, rVec i = 0)
    (fun Jez hJez => ?_) (fun _ (exactZero, ()) hEz => ?_)
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_while_break_state (brkTs := [.bool, i64])
            (lpTs := [i64]) (fun x => x)
            (fun (ez, _, ()) mB => mB = m4 ∧
              (ez = true → ∀ i : Fin ps.n.toNat, rVec i = 0))
            (fun x => x) (fun (zi, ()) => ps.n.toNat - zi.toNat)
            (fun (zi, ()) mL => mL = m4 ∧ zi.toNat ≤ ps.n.toNat ∧
              ∀ i : Fin ps.n.toNat, i.val < zi.toNat → rVec i = 0)
            (fun _ _ _ ⟨hmB, hB⟩ => by subst hmB; sym => fsteps; tactic => exact hB)
            (fun _ _ (zi, ()) mL _ ihz ⟨hmL, hziLe, hziInv⟩ => ?_)
            (fun _ _ _ _ => by
              sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩)
          subst hmL
          sym =>
            fsteps_nogrp
            · tactic => exact ⟨rfl, fun h => nomatch h⟩
            · tactic =>
                have hziLt : zi.toNat < ps.n.toNat := by assumption
                exact (bv64_measure_sub1 hziLt hnLt64).2.2
            · tactic =>
                have hziLt : zi.toNat < ps.n.toNat := by assumption
                obtain ⟨hzi1, hzi1Le, _⟩ := bv64_measure_sub1 hziLt hnLt64
                refine ⟨rfl, hzi1Le, fun i hi => ?_⟩
                rw [hzi1] at hi
                by_cases hik : i.val = zi.toNat
                · have hgr : rWs3[zi.toNat]'(by omega) = rWs3.getD i.val 0#64 :=
                    getElem_eq_getD rWs3 0#64 (by omega) hik.symm
                  have hcf : fcmpLeaf .ne .d (rWs3[zi.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  by_cases hv0 : rVec i = 0
                  · exact hv0
                  · exfalso
                    have h1 := (fcmpLeaf_ne_zero_iff (hBothFin i).1).mpr hv0
                    rw [hgr] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
                · exact hziInv i (by omega)
            · tactic =>
                have hziNot : ¬zi.toNat < ps.n.toNat := by assumption
                have hziEq : zi.toNat = ps.n.toNat := nat_eq_of_le_not_lt hziLe hziNot
                exact ⟨rfl, fun _ i => hziInv i (by omega)⟩
      · tactic => exact fun h => nomatch h
  · peel_blocks
    refine wp_join_same_eb (ts := [f64])
      (fun xs => f64IsFinite xs.1 = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
          normSq (P.res β) ≤ f64ValRat xs.1)
      (fun Jr2z hJr2z => ?_)
      (fun _ (r2Out, ()) hr2z => by
        peel_blocks; sym => fsteps; tactic =>
          have hm41Back : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1
            R m4 := by
            rw [← hRz] at hmR
            unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
              BwenDsOutStruct.toWords at hmR
            unfold DsPfMem; exact sep_cast hmR (by ac_rfl)
          exact ⟨hr2z, out1, hme1, hm41Back⟩)
    sym =>
      fsteps_nogrp
      · tactic =>
          have hezT : exactZero = true := by assumption
          intro _ P hVal
          have hPn : ps.n.toNat = P.n := hVal.1
          have hOutP := hOutFull P hVal
          have hRes0 : ∀ i : Fin P.n,
            P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i = 0 := by
            intro i
            have hrow := primalResRowState_at_full hOutP i
            let hi' : Fin ps.n.toNat := ⟨i.val, by omega⟩
            have heq := (primalResRowState_zero_eq hrow (hBothFin hi').1 (hBothFin hi').2).1
            exact heq.symm.trans (hEz hezT hi')
          have hbd := primalFit_exactZero_bound hRes0
          rwa [rangeSum_full] at hbd
      · fcall hAddHi; rename_i sumR hsumR
        fcall hMulHi; rename_i r2Out hr2Out
        fsteps
        tactic =>
          intro hr2F P hVal
          obtain ⟨_, hsumF, hmulLe⟩ := hr2Out hr2F
          obtain ⟨_, _, hsumLe⟩ := hsumR hsumF
          have hbd := pu_normSq_le hNormCtx hR2Bd hsumLe hmulLe
          have hPn : ps.n.toNat = P.n := hVal.1
          have hOutP := hOutFull P hVal
          have hEq : normSq (P.res (fun c => f64ValRat (betaWs.getD c.val 0#64))) =
              normSq rVec := by
            refine normSq_eq_of_dim hPn.symm fun i hiP hiS => ?_
            have hrow := primalResRowState_at_full hOutP ⟨i, hiP⟩
            let hi' : Fin ps.n.toNat := ⟨i, hiS⟩
            have heq := (primalResRowState_zero_eq hrow (hBothFin hi').1 (hBothFin hi').2).1
            exact heq.symm
          rw [hEq]; exact hbd

private theorem ds_pf_fit_join_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr nnz nf etaN inv1mcHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 out1 : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hn1 : 1 ≤ ps.n.toNat) (hn58 : ps.n.toNat < 2 ^ 58) (hnLt64 : ps.n.toNat < 2 ^ 64)
    (hnnzMax : nnz.toNat + 1 < 2 ^ 51)
    (hnfPair : nf = f64OfInt (ps.n.toNat : Int) ∧ f64ValRat nf = (ps.n.toNat : Rat))
    (hrL3 : rWs3.length = ps.n.toNat) (haL3 : aWs3.length = ps.n.toNat)
    (hAllCols : ∀ c : Nat, c < ps.p.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hBothFin : ∀ i : Fin ps.n.toNat,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true)
    (hNormCtx : PuNormCtx ps.n.toNat etaN inv1mcHi)
    (hR2Bd : ∃ d c_eta, d ≤ ps.n.toNat ∧
      c_eta ≤ (ps.n.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat out1.tmp_hi -
        normSq (fun i : Fin ps.n.toNat => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (rWs3.getD i.val 0#64)) +
        c_eta * eta64)
    (hOutFull : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64)) P.p nnz.toNat rWs3 aWs3)
    (hme1 : DsOutMetaEq out1 out0)
    (hm41 : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4)
    (hFail0 : ∀ (outE : BwenDsOutStruct) (mE : Mem 64),
      DsOutMetaEq outE out0 →
      DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outE R mE →
      Q (ivPInfBits, ()) mE)
    (hRetOk : ∀ (fitHi : BitVec 64) (rWsF aWsF : List (BitVec 64))
      (out' : BwenDsOutStruct) (m' : Mem 64),
      rWsF.length = ps.n.toNat → aWsF.length = ps.n.toNat → DsOutMetaEq out' out0 →
      DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWsF aWsF out' R m' →
      (f64IsFinite fitHi = true →
        (∀ c : Nat, c < ps.p.toNat →
          ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
          (1 / 2 : Rat) * normSq (P.res β) ≤ f64ValRat fitHi) →
      Q (fitHi, ()) m') :
    wp Γ Q X (dsPfFitJoinSub work2nPtr outPtr ps.n aPtr nnz nf etaN inv1mcHi) m4 := by
  unfold dsPfFitJoinSub
  have hm4out : (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
        out1.tmp_lo, out1.tmp_hi, out1.inv_1mc_hi, out1.ct_hi, out1.eta_n,
        out1.partial_conj_hi, out1.partial_reg_hi, out1.pS4, out1.pA2_4,
        out1.pCacheVlo, out1.pCacheVhi, out1.pCacheCn, out1.pScreenOut,
        out1.screenBase, out1.certified, out1.screenedCount, out1.errCode] ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 work2nPtr rWs3 ⋆
        array64 aPtr aWs3 ⋆ R)) m4 := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords
    dsimp only [DsPfMem] at hm41; exact sep_cast hm41 (by ac_rfl)
  clear hm41
  generalize hR4 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
    array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R) = R4 at hm4out
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [f64])
        (fun (r2_hi, ()) mJoin =>
          (f64IsFinite r2_hi = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
              let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
              normSq (P.res β) ≤ f64ValRat r2_hi) ∧
          ∃ outJ : BwenDsOutStruct, DsOutMetaEq outJ out0 ∧
            DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3
              outJ R mJoin)
        (fun _ (r2_hi, ()) mJoin ⟨hr2Inv, outJ, hmeJ, hmJ⟩ => by
          clear hm4out
          have hmJout : (array64 outPtr [outJ.D_lo, outJ.P_hi, outJ.gap_hi, outJ.rad_hi,
                outJ.tmp_lo, outJ.tmp_hi, outJ.inv_1mc_hi, outJ.ct_hi, outJ.eta_n,
                outJ.partial_conj_hi, outJ.partial_reg_hi, outJ.pS4, outJ.pA2_4,
                outJ.pCacheVlo, outJ.pCacheVhi, outJ.pCacheCn, outJ.pScreenOut,
                outJ.screenBase, outJ.certified, outJ.screenedCount, outJ.errCode] ⋆
              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 work2nPtr rWs3 ⋆
                array64 aPtr aWs3 ⋆ R)) mJoin := by
            unfold ProbMem BwenProbMem BwenProbStruct.toWords
            dsimp only [DsPfMem] at hmJ; exact sep_cast hmJ (by ac_rfl)
          clear hmJ
          generalize hRfit : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R) = Rfit at hmJout
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i fitHi hFitHi
            fsteps_nogrp
            · tactic =>
                have hmJback := dsPfMem_of_out hRfit hmJout
                refine hRetOk fitHi rWs3 aWs3 outJ mJoin hrL3 haL3 hmeJ hmJback fun hfitF => ?_
                obtain ⟨_, hr2F, hmulLe⟩ := hFitHi hfitF
                have hhalf : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
                rw [hhalf] at hmulLe
                refine ⟨hAllCols, fun P hVal => ?_⟩
                have h1 := hr2Inv hr2F P hVal
                have h2 := Rat.mul_le_mul_of_nonneg_left h1
                  (rat_div_nonneg (a := (1 : Rat)) (b := (2 : Rat)) (by decide) (by decide))
                exact Rat.le_trans h2 hmulLe
            · tactic =>
                refine hFail0 { outJ with errCode := bwenErrPrimalNonfin } _
                  ⟨hmeJ.1, hmeJ.2.1, hmeJ.2.2.1, hmeJ.2.2.2.1, hmeJ.2.2.2.2.1,
                   hmeJ.2.2.2.2.2.1, hmeJ.2.2.2.2.2.2.1, hmeJ.2.2.2.2.2.2.2.1,
                   hmeJ.2.2.2.2.2.2.2.2.1, hmeJ.2.2.2.2.2.2.2.2.2⟩
                  (dsPfMem_of_out hRfit ?_)
                dsimp only [bwenErrPrimalNonfin]; framecalc)
        (fun Jr2 hJr2 => ?_)
      have hm41Back := dsPfMem_of_out hR4 hm4out
      clear hm4out
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hnnz0 : nnz.toNat = 0 := by
              rw [show nnz = 0#64 from by assumption]; rfl
            have hOut0 : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64)) P.p 0 rWs3 aWs3 :=
              fun P hVal => hnnz0 ▸ hOutFull P hVal
            fsplit_wp (ds_pf_fit_z_wp hAddHi hMulHi hnLt64 hrL3 hBothFin hNormCtx
              hR2Bd hOut0 hme1 hm41Back (fun r2_hi mJoin h => hJr2 (r2_hi, ()) mJoin h))
        · ftactic =>
            have hnnzPos : 1 ≤ nnz.toNat := by
              have hne : nnz ≠ 0#64 := by assumption
              have : nnz.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
            have hnnzLe52 : nnz.toNat + 1 < 2 ^ 53 := by omega
            fsplit_wp (ds_pf_fit_nz_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
              hn1 hn58 hnnzPos hnnzMax hnnzLe52 hnfPair haL3 hBothFin hNormCtx
              hR2Bd hOutFull hme1 hm41Back hFail0 (fun r2_hi mJoin h => hJr2 (r2_hi, ()) mJoin h))

private theorem ds_pf_fit_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr nnz : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hMeta : ValidatedMeta ps pb) (_hbetaL : betaWs.length = ps.p.toNat)
    (hAllCols : ∀ j : Nat, j < ps.p.toNat →
      ValidatedColMeta pb j ∧ ColBoxFeas pb j (betaWs.getD j 0#64))
    (hrL3 : rWs3.length = ps.n.toNat) (haL3 : aWs3.length = ps.n.toNat)
    (hnnzLeP : nnz.toNat ≤ ps.p.toNat)
    (hOutFull : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
        P.p nnz.toNat rWs3 aWs3)
    (hm4 : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetFail : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenDsOutStruct) (m' : Mem 64),
      rWs.length = ps.n.toNat → aWs.length = ps.n.toNat →
      DsOutMetaEq outS out0 →
      DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m' →
      Q (ivPInfBits, ()) m')
    (hRetOk : ∀ (fitHi : BitVec 64) (rWs aWs : List (BitVec 64)) (outS : BwenDsOutStruct)
      (m' : Mem 64),
      rWs.length = ps.n.toNat → aWs.length = ps.n.toNat →
      DsOutMetaEq outS out0 →
      DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m' →
      (f64IsFinite fitHi = true →
        (∀ j : Nat, j < ps.p.toNat →
          ValidatedColMeta pb j ∧ ColBoxFeas pb j (betaWs.getD j 0#64)) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          (1 / 2) * normSq (P.res β) ≤ f64ValRat fitHi) →
      Q (fitHi, ()) m') :
    wp Γ Q X (dsPfFitSub work2nPtr outPtr ps.n aPtr nnz) m3 := by
  unfold dsPfFitSub
  have hn1 : 1 ≤ ps.n.toNat := hMeta.1
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnLt64 : ps.n.toNat < 2 ^ 64 := by omega
  have hn58 : ps.n.toNat < 2 ^ 58 := by omega
  have hnnzMax : nnz.toNat + 1 < 2 ^ 51 := by omega
  have hnfExact := uitofp64_exact_lt_2_53 ps.n.toNat (by omega)
  have hm4out : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
        out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n,
        out0.partial_conj_hi, out0.partial_reg_hi, out0.pS4, out0.pA2_4,
        out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
        out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 work2nPtr rWs3 ⋆
        array64 aPtr aWs3 ⋆ R)) m3 := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords
    dsimp only [DsPfMem] at hm4; exact sep_cast hm4 (by ac_rfl)
  clear hm4
  generalize hRpre : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
    array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R) = Rpre at hm4out
  have hFail0 : ∀ (outS : BwenDsOutStruct) (m' : Mem 64),
      DsOutMetaEq outS out0 →
      DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outS R m' →
      Q (ivPInfBits, ()) m' := fun outS m' hme hm' => hRetFail rWs3 aWs3 outS m' hrL3 haL3 hme hm'
  sym =>
    fsteps_nogrp
    fcall hMulHi; rename_i nuHi hnuHi
    fcall hSubLo; rename_i nDenLo hnDenLo
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun _ m' => m' = m3)
        (fun _ _ m' hm' => by
          subst m'
          sym => fsteps; tactic =>
            refine hFail0 { out0 with errCode := bwenErrPrimalNonfin } _
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (dsPfMem_of_out hRpre ?_)
            dsimp only [bwenErrPrimalNonfin]; framecalc)
        (fun Jnf1 hJnf1 => by
          sym =>
            fsteps_nogrp
            all_goals ftactic => try (guard_target = m3 = m3; rfl)
            all_goals ftactic =>
              sym =>
                fcall hDivHi; rename_i nCoeffHi hnCoeffHi
                fsteps_nogrp
                fcall hMulHi; rename_i nEtaNum hnEtaNum
                fcall hDivHi; rename_i etaN hetaN
                fcall hSubLo; rename_i oneMcLo honeMcLo
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := []) (fun _ m' => m' = m3)
                    (fun _ _ m' hm' => by
                      subst m'
                      sym => fsteps; tactic =>
                        refine hFail0 { out0 with errCode := bwenErrPrimalNonfin } _
                          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                            rfl⟩ (dsPfMem_of_out hRpre ?_)
                        dsimp only [bwenErrPrimalNonfin]; framecalc)
                    (fun Jnf2 hJnf2 => by
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic => try (guard_target = m3 = m3; rfl)
                        all_goals ftactic =>
                          sym =>
                            fcall hDivHi; rename_i inv1mcHi hinv1mcHi
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := []) (fun _ m' => m' = m3)
                                (fun _ _ m' hm' => by
                                  subst m'
                                  sym => fsteps; tactic =>
                                    refine hFail0 { out0 with errCode := bwenErrPrimalNonfin } _
                                      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                        rfl⟩ (dsPfMem_of_out hRpre ?_)
                                    dsimp only [bwenErrPrimalNonfin]; framecalc)
                                (fun Jnf3 hJnf3 => by
                                  sym =>
                                    fsteps_nogrp
                                    all_goals ftactic => try (guard_target = m3 = m3; rfl)
                                    all_goals ftactic =>
                                      have hnDenF : f64IsFinite nDenLo = true :=
                                        (f64IsFinite_iff_expMask nDenLo).mpr (by assumption)
                                      have hnDenPos : 0 < f64ValRat nDenLo :=
                                        (fcmpLeaf_gt_zero_iff hnDenF).mp (by assumption)
                                      have honeMcF : f64IsFinite oneMcLo = true :=
                                        (f64IsFinite_iff_expMask oneMcLo).mpr (by assumption)
                                      have honeMcPos : 0 < f64ValRat oneMcLo :=
                                        (fcmpLeaf_gt_zero_iff honeMcF).mp (by assumption)
                                      have hinvF : f64IsFinite inv1mcHi = true :=
                                        (f64IsFinite_iff_expMask inv1mcHi).mpr (by assumption)
                                      have hetaNF : f64IsFinite etaN = true :=
                                        (f64IsFinite_iff_expMask etaN).mpr (by assumption)
                                      have hNormCtx : PuNormCtx ps.n.toNat etaN inv1mcHi := by
                                        obtain ⟨_, hnuF, hnDenLe⟩ := hnDenLo hnDenF
                                        obtain ⟨_, _, hnuLe⟩ := hnuHi hnuF
                                        obtain ⟨_, _, honeMcLe⟩ := honeMcLo honeMcF
                                        obtain ⟨_, _, _, hinvLe⟩ := hinv1mcHi hinvF
                                        obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hetaN hetaNF
                                        obtain ⟨_, _, hnEtaLe⟩ := hnEtaNum hnEtaF
                                        obtain ⟨_, _, _, hnCoeffLe⟩ :=
                                          hnCoeffHi (honeMcLo honeMcF).2.1
                                        change f64ValRat (f64OfInt (ps.n.toNat : Int)) *
                                          f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat nuHi at hnuLe
                                        rw [hnfExact.2, f64ValRat_u64] at hnuLe
                                        change f64ValRat nDenLo ≤ f64ValRat 0x3FF0000000000000#64 -
                                          f64ValRat nuHi at hnDenLe
                                        rw [f64ValRat_one] at hnDenLe
                                        change f64ValRat oneMcLo ≤ f64ValRat 0x3FF0000000000000#64 -
                                          f64ValRat nCoeffHi at honeMcLe
                                        rw [f64ValRat_one] at honeMcLe
                                        change f64ValRat 0x3FF0000000000000#64 / f64ValRat oneMcLo ≤
                                          f64ValRat inv1mcHi at hinvLe
                                        rw [f64ValRat_one] at hinvLe
                                        change f64ValRat (f64OfInt (ps.n.toNat : Int)) * f64ValRat
                                          1#64 ≤
                                          f64ValRat nEtaNum at hnEtaLe
                                        rw [hnfExact.2, f64ValRat_ivEta] at hnEtaLe
                                        have hetaN' : ((ps.n.toNat : Rat) * eta64) / f64ValRat
                                          nDenLo ≤ f64ValRat etaN := by
                                          have hmul := Rat.mul_le_mul_of_nonneg_right
                                            (show (ps.n.toNat : Rat) * eta64 ≤ f64ValRat nEtaNum by
                                              have hnn : (0 : Rat) ≤ (ps.n.toNat : Rat) :=
                                                Rat.natCast_nonneg
                                              have := Rat.mul_nonneg hnn (Rat.le_of_lt eta64_pos)
                                              grind)
                                            (rat_div_nonneg (a := (1 : Rat)) (by decide) hnDenPos)
                                          have he1 : ((ps.n.toNat : Rat) * eta64) *
                                            (1 / f64ValRat nDenLo) =
                                              ((ps.n.toNat : Rat) * eta64) / f64ValRat nDenLo := by
                                                grind
                                          have he2 : f64ValRat nEtaNum * (1 / f64ValRat nDenLo) =
                                              f64ValRat nEtaNum / f64ValRat nDenLo := by grind
                                          grind
                                        have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
                                          Rat.le_trans (rat_div_nonneg (by decide) honeMcPos) hinvLe
                                        exact ⟨nuHi, nDenLo, nCoeffHi, oneMcLo, hnuLe, hnDenLe,
                                          hnDenPos,
                                          hnCoeffLe, hetaN', honeMcLe, honeMcPos, hinvLe, hinvNN⟩
                                      refine head_wp_call
                                        (vs := (work2nPtr, aPtr, ps.n, outPtr + 32#64, outPtr +
                                          40#64, ())) rfl
                                        (hDotNorm _ m3 _ X ⟨rWs3, aWs3, out0.tmp_lo, out0.tmp_hi, _,
                                          dsPfMem_split_tmp (dsPfMem_of_out hRpre hm4out),
                                            fun _ hmR => dsPf_view_r_a hmR,
                                          hrL3, haL3, hn58, fun ok1 s1 r2Raw m4 hmDot1 hok1 => ?_⟩)
                                      let out1 : BwenDsOutStruct :=
                                        { out0 with tmp_lo := s1, tmp_hi := r2Raw }
                                      have hm41 : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps
                                        pb betaWs rWs3 aWs3
                                          out1 R m4 := dsPfMem_join_tmp hmDot1
                                      clear hmDot1 hm4out
                                      cases ok1
                                      · have hm41out : (array64 outPtr [out1.D_lo, out1.P_hi,
                                          out1.gap_hi, out1.rad_hi,
                                              out1.tmp_lo, out1.tmp_hi, out1.inv_1mc_hi, out1.ct_hi,
                                                out1.eta_n,
                                              out1.partial_conj_hi, out1.partial_reg_hi, out1.pS4,
                                                out1.pA2_4,
                                              out1.pCacheVlo, out1.pCacheVhi, out1.pCacheCn,
                                                out1.pScreenOut,
                                              out1.screenBase, out1.certified, out1.screenedCount,
                                                out1.errCode] ⋆ Rpre) m4 := by
                                          rw [← hRpre]
                                          unfold ProbMem BwenProbMem BwenProbStruct.toWords
                                          dsimp only [DsPfMem] at hm41
                                          exact sep_cast hm41 (by ac_rfl)
                                        clear hm41
                                        sym =>
                                          fsteps
                                          tactic =>
                                            refine hFail0 { out1 with errCode :=
                                              bwenErrPrimalNonfin } _
                                              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                                rfl⟩ (dsPfMem_of_out hRpre ?_)
                                            dsimp only [out1, bwenErrPrimalNonfin]; framecalc
                                      obtain ⟨_, _, _, hBothFin, _, hR2Bd⟩ := hok1 rfl
                                      have hme1 : DsOutMetaEq out1 out0 :=
                                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                                      have hnfPair : packFloat .d
                                        (UnpackedFloat.ofInt .binary64 (ps.n.toNat : Int)) =
                                          f64OfInt (ps.n.toNat : Int) ∧
                                          f64ValRat
                                            (packFloat .d
                                              (UnpackedFloat.ofInt .binary64 (ps.n.toNat : Int))) =
                                          (ps.n.toNat : Rat) :=
                                        ⟨rfl, hnfExact.2⟩
                                      sym =>
                                        fstep
                                        ftactic =>
                                          fsplit_wp (ds_pf_fit_join_wp (out1 := out1)
                                            (nf := packFloat .d
                                              (UnpackedFloat.ofInt .binary64 (ps.n.toNat : Int)))
                                            hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
                                            hn1 hn58 hnLt64 hnnzMax hnfPair hrL3 haL3 hAllCols
                                              hBothFin hNormCtx
                                            hR2Bd hOutFull hme1 hm41 hFail0 hRetOk))))

/-! ## 4. Sparse Vectorized Residual Accumulation (`dsPfResSub`) & Main Theorem -/

private theorem ds_pf_res_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenDsOutStruct}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hMeta : ValidatedMeta ps pb) (hbetaL : betaWs.length = ps.p.toNat)
    (hAllCols : ∀ j : Nat, j < ps.p.toNat →
      ValidatedColMeta pb j ∧ ColBoxFeas pb j (betaWs.getD j 0#64))
    (hrL0 : rWs.length = ps.n.toNat) (haL0 : aWs.length = ps.n.toNat)
    (hInitAll : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64)) 0 0 rWs aWs)
    (hml : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml)
    (hRetFail : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenDsOutStruct) (m' : Mem 64),
      rWs.length = ps.n.toNat → aWs.length = ps.n.toNat →
      DsOutMetaEq outS out0 →
      DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m' →
      Q (ivPInfBits, ()) m')
    (hRetOk : ∀ (fitHi : BitVec 64) (rWs aWs : List (BitVec 64)) (outS : BwenDsOutStruct)
      (m' : Mem 64),
      rWs.length = ps.n.toNat → aWs.length = ps.n.toNat →
      DsOutMetaEq outS out0 →
      DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m' →
      (f64IsFinite fitHi = true →
        (∀ j : Nat, j < ps.p.toNat →
          ValidatedColMeta pb j ∧ ColBoxFeas pb j (betaWs.getD j 0#64)) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          (1 / 2) * normSq (P.res β) ≤ f64ValRat fitHi) →
      Q (fitHi, ()) m') :
    wp Γ Q X (dsPfResSub probPtr betaPtr work2nPtr outPtr ps.n ps.p aPtr) ml := by
  unfold dsPfResSub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnLt64 : ps.n.toNat < 2 ^ 64 := by omega
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
         array (t := i32) ps.pGroupKind pb.gKindWs ⋆
         array64 ps.pGroupW pb.gWws
  obtain ⟨R_l3, hRl3Def⟩ : ∃ R_l3 : Mem 64 → Prop,
      R_l3 = (array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        grpMem ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
          out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n,
          out0.partial_conj_hi, out0.partial_reg_hi, out0.pS4, out0.pA2_4,
          out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
          out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) := ⟨_, rfl⟩
  have hmL3 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
        ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := by
    dsimp only [DsPfMem] at hml; rw [hRl3Def]; exact sep_cast hml (by dsimp only [grpMem]; ac_rfl)
  clear hml
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j3, nnz, ()) m3 =>
      j3.toNat ≤ ps.p.toNat ∧ nnz.toNat ≤ j3.toNat ∧
      ∃ rWs3 aWs3 : List (BitVec 64),
        rWs3.length = ps.n.toNat ∧ aWs3.length = ps.n.toNat ∧
        (∀ (P : UnifiedProb), ValidatedProb ps pb P →
          PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
            j3.toNat nnz.toNat rWs3 aWs3) ∧
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
            ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
            ps.pGroupW] ⋆
          array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_l3) m3)
    (fun (j3, _, ()) => ps.p.toNat - j3.toNat)
    (fun J3 hJ3 => ?_) (fun J3 (j3, nnz, ()) m3 hinv3 ih3 => ?_)
  · sym => fsteps
           tactic => exact ⟨Nat.zero_le _, Nat.zero_le _, rWs, aWs, hrL0, haL0, hInitAll, hmL3⟩
  clear hmL3
  rcases hinv3 with ⟨hjLe3, hnnzLe3, rWs3, aWs3, hrL3, haL3, hOut3, hm3⟩
  sym =>
    fsteps_nogrp
    · -- Loop 3 body: join point after `if (bj != 0.0)`
      fstep
      ftactic =>
        have hjLt3 : j3.toNat < ps.p.toNat := by omega
        have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64)) (m' : Mem 64),
            nnz'.toNat ≤ j3.toNat + 1 →
            rWs'.length = ps.n.toNat → aWs'.length = ps.n.toNat →
            (∀ (P : UnifiedProb), ValidatedProb ps pb P →
              PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
                (j3.toNat + 1) nnz'.toNat rWs' aWs') →
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
              array64 work2nPtr rWs' ⋆ array64 aPtr aWs' ⋆ R_l3) m' →
            J (nnz', ()) m' := by
          intro nnz' rWs' aWs' m' hnnzN hr' ha' hOutNext hmNext
          apply hJ (nnz', ()) m'
          sym =>
            fsteps
            · tactic => have hj1 := bv64_add1_toNat j3 (by omega); rw [hj1]; omega
            · tactic =>
                have hj1 := bv64_add1_toNat j3 (by omega)
                exact ⟨by rw [hj1]; omega, by rw [hj1]; omega, rWs', aWs', hr', ha',
                  fun P hVal => hj1.symm ▸ hOutNext P hVal, hmNext⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · -- Branch `bj != 0.0`: `v4f64` loop (`while k < n4`) + scalar tail (`while k < n`)
            ftactic =>
              have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 := bv64_add1_toNat nnz (by omega)
              have hn4Eq : (ps.n.toNat &&& 18446744073709551612) = ps.n.toNat - ps.n.toNat % 4 :=
                bv64_and_not_pow2_sub1_toNat 2 (by decide) ps.n
              let n4 := ps.n.toNat - ps.n.toNat % 4
              let xjOff : Nat := j3.toNat * ps.n.toNat
              have hxjMul : (j3 * ps.n).toNat = xjOff := by
                rw [BitVec.toNat_mul]
                have h1 := Nat.mul_le_mul (show j3.toNat ≤ 1048576 by omega)
                  (show ps.n.toNat ≤ 1048576 by omega)
                exact Nat.mod_eq_of_lt (by omega)
              have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j3 * ps.n) * 8#64 :=
                (addr_mul8 ps.pX (j3 * ps.n) xjOff hxjMul).symm
              have hxjBound : xjOff + ps.n.toNat ≤ pb.xWs.length := by
                dsimp only [xjOff]
                have h1 : (j3.toNat + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                  Nat.mul_le_mul_right ps.n.toNat (by omega)
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1; omega
              obtain ⟨xjWs, hxjWsDef⟩ : ∃ xjWs : List (BitVec 64),
                  xjWs = (pb.xWs.drop xjOff).take ps.n.toNat := ⟨_, rfl⟩
              have hxjWsL : xjWs.length = ps.n.toNat := by rw [hxjWsDef]; simp; omega
              obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop,
                  Rxj = (array64 ps.pX (pb.xWs.take xjOff) ⋆
                    array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + ps.n.toNat)))
                      (pb.xWs.drop (xjOff + ps.n.toNat))) := ⟨_, rfl⟩
              have hSliceEq : array64 ps.pX pb.xWs =
                  (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆ Rxj) := by
                rw [hxjWsDef, hRxjDef,
                  array64_slice_out ps.pX pb.xWs xjOff ps.n.toNat hxjBound, hxjAddr]
              obtain ⟨R_in, hRinDef⟩ : ∃ R_in : Mem 64 → Prop,
                  R_in = (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                      ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                    Rxj ⋆ array64 betaPtr betaWs ⋆ R_l3) := ⟨_, rfl⟩
              have hmIn0 : (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆
                  array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 := by
                rw [hSliceEq] at hm3; rw [hRinDef]; exact sep_cast hm3 (by ac_rfl)
              clear hm3
              generalize hxjPtrDef : ps.pX + (j3 * ps.n) * 8#64 = xjPtr at hSliceEq hmIn0 ⊢
              have hxjGet : ∀ (P : UnifiedProb) (hVal : ValidatedProb ps pb P)
                  (idx : Nat) (hi : idx < P.n),
                    f64ValRat (xjWs[idx]'(by have := hVal.1; omega)) =
                      P.X ⟨idx, hi⟩ ⟨j3.toNat, by have := hVal.2.1; omega⟩ := by
                intro P hVal idx hi
                have hPn := hVal.1; have hPp := hVal.2.1
                have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hget : xjWs[idx]'(by omega) = pb.xWs.getD (j3.toNat * P.n + idx) 0#64 := by
                  simp only [hxjWsDef, xjOff, hPn, List.getElem_take, List.getElem_drop]
                  have hltX : j3.toNat * P.n + idx < pb.xWs.length := by
                    dsimp only [xjOff] at hxjBound; rw [← hPn]; omega
                  exact getElem_eq_getD pb.xWs 0#64 hltX rfl
                rw [hget]; exact (hX ⟨idx, hi⟩ ⟨j3.toNat, by omega⟩).2
              have hgbj : ∀ (P : UnifiedProb) (hVal : ValidatedProb ps pb P),
                  f64ValRat (betaWs[j3.toNat]'(by omega)) =
                    (fun c : Fin P.p => f64ValRat (betaWs.getD c.val 0#64))
                      ⟨j3.toNat, by have := hVal.2.1; omega⟩ := fun P hVal => by
                dsimp only; rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]
              refine wp_loop_inv_mu (ts := [i64])
                (fun (k, ()) m3a =>
                  k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
                  ∃ rW aW : List (BitVec 64),
                    rW.length = ps.n.toNat ∧ aW.length = ps.n.toNat ∧
                    (∀ (P : UnifiedProb), ValidatedProb ps pb P →
                      PrimalResColInnerInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
                        j3.toNat nnz.toNat k.toNat rW aW) ∧
                    (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
                (fun (k, ()) => n4 - k.toNat)
                (fun J3a hJ3a => by
                  sym => fsteps; tactic =>
                    exact ⟨Nat.zero_le _, rfl, rWs3, aWs3, hrL3, haL3,
                      fun P hVal => primalResColInnerInv_of_outer (hOut3 P hVal), hmIn0⟩)
                (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
              clear hmIn0
              rcases hinv3a with ⟨hkLe, hkMod4, rW, aW, hrWL, haWL, hCol, hm3a⟩
              have hkMul : k.toNat = 4 * (k.toNat / 4) := by omega
              have hn4Mul : (ps.n.toNat &&& 18446744073709551612) = 4 * (ps.n.toNat / 4) := by omega
              have hn4Bound : 4 * (ps.n.toNat / 4) ≤ ps.n.toNat := by omega
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hkLt : k.toNat < n4 := by omega
                    have hk4 : (k + (4 : BitVec 64)).toNat = k.toNat + 4 :=
                      bv64_add_toNat k 4 (by change k.toNat + 4 < 2 ^ 64; omega)
                    rw [hk4]; omega
                · tactic =>
                    rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ a0 ha0 _ pa0 hpa0 _ hmFin
                    have hkLt : k.toNat < n4 := by omega
                    have hk4 : (k + (4 : BitVec 64)).toNat = k.toNat + 4 :=
                      bv64_add_toNat k 4 (by change k.toNat + 4 < 2 ^ 64; omega)
                    have hStep : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                        PrimalResColInnerInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
                          j3.toNat nnz.toNat (k + 4#64).toNat pr0 pa0 := fun P hVal => by
                      have hPn := hVal.1; have hPp := hVal.2.1
                      have hS := primalResColInnerInv_stepVec4 (P := P)
                        (by omega) (by omega) (by omega) (hCol P hVal)
                        (hxjGet P hVal) (hgbj P hVal)
                        (lane_splatV4 (betaWs[j3.toNat]'(by omega))) hp0 hr0 ha0
                      rw [← hpr0, ← hpa0] at hS; exact hk4.symm ▸ hS
                    have hprL : pr0.length = ps.n.toNat := by
                      rw [hpr0, List.length_append, List.length_append, List.length_take,
                        List.length_drop, vecF64ToList_length, hrWL,
                          Nat.min_eq_left (by omega)]; omega
                    have hpaL : pa0.length = ps.n.toNat := by
                      rw [hpa0, List.length_append, List.length_append, List.length_take,
                        List.length_drop, vecF64ToList_length, haWL,
                          Nat.min_eq_left (by omega)]; omega
                    exact ⟨by omega, by omega, pr0, pa0, hprL, hpaL, hStep,
                      sep_cast hmFin (by ac_rfl)⟩
                · -- Scalar tail `while (k < n)`
                  ftactic =>
                    refine wp_loop_inv_mu (ts := [i64])
                      (fun (kt, ()) m3b =>
                        kt.toNat ≤ ps.n.toNat ∧
                        ∃ rWt aWt : List (BitVec 64),
                          rWt.length = ps.n.toNat ∧ aWt.length = ps.n.toNat ∧
                          (∀ (P : UnifiedProb), ValidatedProb ps pb P →
                            PrimalResColInnerInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
                              j3.toNat nnz.toNat kt.toNat rWt aWt) ∧
                          (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆
                            R_in) m3b)
                      (fun (kt, ()) => ps.n.toNat - kt.toNat)
                      (fun J3b hJ3b => by
                        sym => fsteps; tactic => exact ⟨by omega, rW, aW, hrWL, haWL, hCol, hm3a⟩)
                      (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
                    clear hm3a
                    rcases hinv3b with ⟨hktLe, rWt, aWt, hrWtL, haWtL, hColT, hm3b⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hktLt : kt.toNat < ps.n.toNat := by assumption
                          exact (bv64_measure_sub1 hktLt hnLt64).2.2
                      · tactic =>
                          rename_i pk hpk rk hrk _ pr hpr _ _ hak _ pa hpa _ hmFin
                          have hktLt : kt.toNat < ps.n.toNat := by assumption
                          obtain ⟨hkt1, hkt1Le, _⟩ := bv64_measure_sub1 hktLt hnLt64
                          have hgr := getElem_eq_getD rWt 0#64
                            (i := kt.toNat) (j := kt.toNat) (hrWtL.symm ▸ hktLt) rfl
                          have hga := getElem_eq_getD aWt 0#64
                            (i := kt.toNat) (j := kt.toNat) (haWtL.symm ▸ hktLt) rfl
                          rw [hgr] at hrk; rw [hga] at hak
                          subst hpr hpa
                          refine ⟨hkt1Le, rWt.set kt.toNat rk, aWt.set kt.toNat _,
                            by simp [hrWtL], by simp [haWtL], fun P hVal => ?_,
                              sep_cast hmFin (by ac_rfl)⟩
                          have hPn := hVal.1; have hPp := hVal.2.1
                          have hS1 := primalResColInnerInv_step1 (P := P) (by omega) (by omega)
                            (hColT P hVal) (hxjGet P hVal kt.toNat (by omega))
                            (hgbj P hVal) hpk hrk hak
                          exact hkt1.symm ▸ hS1
                      · tactic =>
                          have hktNot : ¬kt.toNat < ps.n.toNat := by assumption
                          have hktEq : kt.toNat = ps.n.toNat := nat_eq_of_le_not_lt hktLe hktNot
                          have hmBack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX,
                                ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                              array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                              array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_l3) m3b := by
                            rw [hSliceEq]; rw [hRinDef] at hm3b; exact sep_cast hm3b (by ac_rfl)
                          exact hJcolOk (nnz + 1#64) rWt aWt m3b (by omega) hrWtL haWtL
                            (fun P hVal => by
                              have hPn := hVal.1; have hPp := hVal.2.1
                              have hDone := primalResOuterInv_of_col_done (P := P)
                                (by omega) (by omega) ((hktEq.trans hPn) ▸ hColT P hVal)
                              exact hnnz1.symm ▸ hDone) hmBack
          · -- Branch `bj == 0.0`
            tactic =>
              have hbjF : f64IsFinite (betaWs.getD j3.toNat 0#64) = true :=
                (hAllCols j3.toNat hjLt3).2.1
              have hgb : betaWs[j3.toNat]'(by omega) = betaWs.getD j3.toNat 0#64 :=
                getElem_eq_getD betaWs 0#64 (by omega) rfl
              have hbj0 : f64ValRat (betaWs.getD j3.toNat 0#64) = 0 := by
                by_cases h0 : f64ValRat (betaWs.getD j3.toNat 0#64) = 0
                · exact h0
                · exfalso
                  have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
                  have hcf : fcmpLeaf .ne .d (betaWs[j3.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  rw [hgb] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
              exact hJcolOk nnz rWs3 aWs3 m3 (by omega) hrL3 haL3
                (fun P hVal => by
                  have hPp := hVal.2.1
                  exact primalResOuterInv_step_zero (P := P) (by omega) (hOut3 P hVal) hbj0) hm3
    · -- Exit Loop 3 (`j3 = p`): hand off to `ds_pf_fit_wp`
      ftactic =>
        have hj3Eq : j3.toNat = ps.p.toNat := by omega
        have hm4 : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3 :=
          by
          rw [hRl3Def] at hm3; dsimp only [DsPfMem]
          exact sep_cast hm3 (by dsimp only [grpMem]; ac_rfl)
        have hOutFull : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
              P.p nnz.toNat rWs3 aWs3 := fun P hVal => by
          have hPp := hVal.2.1; have h1 := hOut3 P hVal; rw [hj3Eq, hPp] at h1; exact h1
        have hnnzLeP : nnz.toNat ≤ ps.p.toNat := Nat.le_trans hnnzLe3 (Nat.le_of_eq hj3Eq)
        fsplit_wp (ds_pf_fit_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm hMeta hbetaL hAllCols
          hrL3 haL3 hnnzLeP hOutFull hm4 hRetFail hRetOk)

public theorem bwen_ds_primal_fit_hi_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec) :
    ∀ xs m Q X, bwenDsPrimalFitHiSpec xs m Q X →
      Func.wp Γ bwen_ds_primal_fit_hi_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, betaWs, w2nWs, out0, R, hm, hMeta, hbetaL, hw2nL, hQ⟩
  unfold Func.wp bwen_ds_primal_fit_hi_body
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hyL : pb.yWs.length = ps.n.toNat := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  let rWs0 : List (BitVec 64) := w2nWs.take ps.n.toNat
  let aWs0 : List (BitVec 64) := w2nWs.drop ps.n.toNat
  have hrWs0L : rWs0.length = ps.n.toNat := List.length_take_of_le (by omega)
  have haWs0L : aWs0.length = ps.n.toNat := by simp [aWs0, hw2nL]; omega
  have hmUnf0 : DsPfMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb
      betaWs rWs0 aWs0 out0 R mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords at hm
    rw [array64_split_at work2nPtr w2nWs ps.n.toNat (by omega),
      (addr_mul8 work2nPtr ps.n ps.n.toNat rfl).symm] at hm
    dsimp only [DsPfMem]; exact sep_cast hm (by dsimp only [rWs0, aWs0]; ac_rfl)
  clear hm
  dsimp only [DsPfMem] at hmUnf0
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
      have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * ps.n.toNat) = aPtr :=
        (addr_mul8 work2nPtr ps.n ps.n.toNat rfl).symm.trans haPtrDef
      have hRetFail : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenDsOutStruct) (m' : Mem 64),
          rWs.length = ps.n.toNat → aWs.length = ps.n.toNat →
          DsOutMetaEq outS out0 →
          DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m' →
          Q (ivPInfBits, ()) m' := fun rWs aWs outS m' hrL haL hme hm' => by
        refine hQ ivPInfBits (rWs ++ aWs) outS m' (by simp [hrL, haL]; omega) hme ?_
          (fun h => by rw [f64IsFinite_pinf] at h; cases h)
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
        dsimp only [DsPfMem] at hm'
        rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
        exact sep_cast hm' (by ac_rfl)
      have hRetOk : ∀ (fitHi : BitVec 64) (rWs aWs : List (BitVec 64)) (outS : BwenDsOutStruct)
          (m' : Mem 64),
          rWs.length = ps.n.toNat → aWs.length = ps.n.toNat →
          DsOutMetaEq outS out0 →
          DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m' →
          (f64IsFinite fitHi = true →
            (∀ j : Nat, j < ps.p.toNat →
              ValidatedColMeta pb j ∧ ColBoxFeas pb j (betaWs.getD j 0#64)) ∧
            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
              let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
              (1 / 2) * normSq (P.res β) ≤ f64ValRat fitHi) →
          Q (fitHi, ()) m' := fun fitHi rWs aWs outS m' hrL haL hme hm' hres => by
        refine hQ fitHi (rWs ++ aWs) outS m' (by simp [hrL, haL]; omega) hme ?_ hres
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
        dsimp only [DsPfMem] at hm'
        rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
        exact sep_cast hm' (by ac_rfl)
      -- Loop 1: `bwen_ds_validate_col_meta(prob, j, beta[j])`
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => j.toNat ≤ ps.p.toNat ∧
          ∀ k : Nat, k < j.toNat →
            ValidatedColMeta pb k ∧ ColBoxFeas pb k (betaWs.getD k 0#64))
        (fun (j, ()) => ps.p.toNat - j.toNat)
        (fun J1 hJ1 => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
        (fun J1 (j, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hjLe, hCols⟩
      sym =>
        fsteps_nogrp
        · -- Call `bwen_ds_validate_col_meta`
          ftactic =>
            have hjLt : j.toNat < ps.p.toNat := by assumption
            have hmP : (ProbMem probPtr ps pb ⋆
                (array64 betaPtr betaWs ⋆ array64 work2nPtr rWs0 ⋆ array64 aPtr aWs0 ⋆
                 BwenDsOutMem outPtr out0 ⋆ R)) mem := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
              exact sep_cast hmUnf0 (by ac_rfl)
            refine head_wp_call (vs := (probPtr, j, betaWs[j.toNat]'(by omega), ())) rfl
              (hValCol _ mem _ X ⟨ps, pb, _, hmP, hMeta, hjLt, fun ok hok => ?_⟩)
            cases ok
            · sym =>
                fsteps_nogrp
                tactic =>
                  refine hRetFail rWs0 aWs0 { out0 with errCode := bwenErrPrimalInfeas } _
                    hrWs0L haWs0L ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
                  dsimp only [DsPfMem, bwenErrPrimalInfeas]; framecalc
            · sym =>
                fsteps_nogrp
                · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
                · tactic =>
                    have hj1 := bv64_add1_toNat j (by omega)
                    refine ⟨by rw [hj1]; omega, fun k hk => ?_⟩
                    rw [hj1] at hk
                    by_cases hkj : k < j.toNat
                    · exact hCols k hkj
                    · obtain rfl : k = j.toNat := by omega
                      have h := hok rfl
                      rwa [getElem_eq_getD betaWs 0#64 (by omega) rfl] at h
        · -- Loop 2: `r_hat[i] = y[i]`, `abs_hat[i] = iv_abs(y[i])`
          ftactic =>
            have hjEq : j.toNat = ps.p.toNat := by omega
            have hAllCols : ∀ k : Nat, k < ps.p.toNat →
                ValidatedColMeta pb k ∧ ColBoxFeas pb k (betaWs.getD k 0#64) :=
              fun k hk => hCols k (by omega)
            refine wp_loop_inv_mu (ts := [i64])
              (fun (i, ()) m2 => i.toNat ≤ ps.n.toNat ∧
                ∃ rW aW : List (BitVec 64),
                  rW.length = ps.n.toNat ∧ aW.length = ps.n.toNat ∧
                  (∀ k : Nat, k < i.toNat →
                    rW.getD k 0#64 = pb.yWs.getD k 0#64 ∧
                    aW.getD k 0#64 = (pb.yWs.getD k 0#64 &&& ivAbsMask)) ∧
                  DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rW aW out0 R m2)
              (fun (i, ()) => ps.n.toNat - i.toNat)
              (fun J2 hJ2 => by
                sym => fsteps; tactic =>
                  exact ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L,
                    fun _ h => by simp at h, hmUnf0⟩)
              (fun J2 (i, ()) m2 hinv2 ih2 => ?_)
            clear hmUnf0
            rcases hinv2 with ⟨hiLe, rW, aW, hrWL, haWL, hInit, hm2⟩
            have hm2u := hm2; dsimp only [DsPfMem] at hm2u; clear hm2
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hiLt : i.toNat < ps.n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < ps.n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by omega)
                  let yi := pb.yWs[i.toNat]'(by omega)
                  refine ⟨by rw [hi1]; omega, rW.set i.toNat yi,
                    aW.set i.toNat (yi &&& ivAbsMask), by simp [hrWL], by simp [haWL],
                    fun k hk => ?_, ?_⟩
                  · rw [hi1] at hk
                    by_cases hki : k < i.toNat
                    · have hne : i.toNat ≠ k := by omega
                      have hg1 : (rW.set i.toNat yi).getD k 0#64 = rW.getD k 0#64 := by
                        simp [List.getD_eq_getElem?_getD, hne]
                      have hg2 : (aW.set i.toNat (yi &&& ivAbsMask)).getD k 0#64 =
                        aW.getD k 0#64 := by
                        simp [List.getD_eq_getElem?_getD, hne]
                      rw [hg1, hg2]; exact hInit k hki
                    · obtain rfl : k = i.toNat := by omega
                      have hg1 : (rW.set i.toNat yi).getD i.toNat 0#64 = yi := by
                        simp [List.getD_eq_getElem?_getD, show i.toNat < rW.length by omega]
                      have hg2 : (aW.set i.toNat (yi &&& ivAbsMask)).getD i.toNat 0#64 =
                        (yi &&& ivAbsMask) := by
                        simp [List.getD_eq_getElem?_getD, show i.toNat < aW.length by omega]
                      rw [hg1, hg2]
                      have hgy : yi = pb.yWs.getD i.toNat 0#64 :=
                        getElem_eq_getD _ 0#64 (by omega) rfl
                      exact ⟨hgy, by rw [hgy]⟩
                  · dsimp only [DsPfMem, yi, ivAbsMask]; framecalc
              · ftactic =>
                  have hiEq : i.toNat = ps.n.toNat := by omega
                  have hInitAll : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                      PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
                        0 0 rW aW := fun P hVal => by
                    have hPn := hVal.1
                    have hY := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    exact primalResOuterInv_of_init (by rw [hrWL, hPn]) (by rw [haWL, hPn])
                      (fun k => (hY k).2) (fun k => hInit k.val (by omega))
                  fsplit_wp (ds_pf_res_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
                    hMeta hbetaL hAllCols hrWL haWL hInitAll hm2u hRetFail hRetOk)

#assert_std3 bwen_ds_primal_fit_hi_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.PrimalFit
