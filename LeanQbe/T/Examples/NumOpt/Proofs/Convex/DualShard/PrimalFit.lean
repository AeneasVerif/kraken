/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.PrimalFit`: Verified WP Proof for `bwen_ds_primal_fit_hi` (`<= std3`)

Verifies `bwen_ds_primal_fit_hi` (`bwen_dual_shard.h`) within the default heartbeat budget:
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
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

/-! ## 1. Pure Helpers & Memory Packaging -/

private theorem rat_sub_add (a b c : Rat) : a - (b + c) = a - b - c := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem nat_eq_of_lt_succ_not_lt {a b : Nat} (h1 : a < b + 1) (h2 : ¬a < b) : a = b :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp h1) (Nat.not_lt.mp h2)

private theorem nat_eq_mul_div_of_mod_zero {n k : Nat} (h : n % k = 0) : n = k * (n / k) := by
  have hd := Nat.div_add_mod n k; rw [h, Nat.add_zero] at hd; exact hd.symm

private theorem splice_vec4_len {n k : Nat} {ws : List (BitVec 64)} {v : Val (Ty.vec 2 f64)}
    (hL : ws.length = n) (hk : k + 4 ≤ n) :
    (ws.take k ++ vecF64ToList 2 v ++ ws.drop (k + 4)).length = n := by
  rw [List.length_append, List.length_append, List.length_take, List.length_drop,
    vecF64ToList_length, hL, Nat.min_eq_left (Nat.le_trans (Nat.le_add_right k 4) hk)]
  exact Nat.add_sub_of_le hk

private theorem dsOutMetaEq_refl (out : BwenDsOutStruct) : DsOutMetaEq out out :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private abbrev dsProbArr (p : BitVec 64) (ps : BwenProbStruct) : Mem 64 → Prop :=
  array64 p [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]

private abbrev dsOutArr (p : BitVec 64) (o : BwenDsOutStruct) : Mem 64 → Prop :=
  array64 p [o.D_lo, o.P_hi, o.gap_hi, o.rad_hi, o.tmp_lo, o.tmp_hi,
    o.inv_1mc_hi, o.ct_hi, o.eta_n, o.partial_conj_hi, o.partial_reg_hi,
    o.pS4, o.pA2_4, o.pCacheVlo, o.pCacheVhi, o.pCacheCn, o.pScreenOut,
    o.screenBase, o.certified, o.screenedCount, o.errCode]

private abbrev dsGrpMem (ps : BwenProbStruct) (pb : ProbBufs) : Mem 64 → Prop :=
  if ps.nGroups = 0#64 then emp
  else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
       array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws

private abbrev DsPfMem (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs rWs aWs : List (BitVec 64)) (out : BwenDsOutStruct)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  dsProbArr probPtr ps ⋆
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  dsGrpMem ps pb ⋆
  array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
  dsOutArr outPtr out ⋆ R

private theorem dsOutMem_split_tmp (p : BitVec 64) (s : BwenDsOutStruct) :
    BwenDsOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64)
           [s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi, s.partial_reg_hi,
            s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn,
            s.pScreenOut, s.screenBase, s.certified, s.screenedCount, s.errCode])) := by
  dsimp only [BwenDsOutMem]
  rw [array64_split_at p s.toWords 4 (Nat.le_add_right 4 17),
    array64_split_add p (s.toWords.drop 4) 4 2 (Nat.le_add_right 2 15)]
  dsimp only [BwenDsOutStruct.toWords]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆ (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) _)) = _
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl, sep_emp,
    sep_comm (array64 p _), sep_assoc, sep_assoc, sep_comm (array64 (p + 48#64) _), ← sep_assoc]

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
    dsimp only [DsPfMem] at hm
    dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem, BwenDsOutStruct.toWords]
    fperm hm
  rw [dsOutMem_split_tmp] at h1
  fperm h1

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
    rw [dsOutMem_split_tmp]; fperm hm
  dsimp only [DsPfMem]
  dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
    BwenDsOutStruct.toWords] at h1
  fperm h1

private theorem dsPf_view_r_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 work2nPtr rWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 aPtr aWs ⋆ Rest, fperm% hm⟩, ⟨array64 work2nPtr rWs ⋆ Rest, fperm% hm⟩⟩

private theorem dsPf_view_a_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 aPtr aWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  let h : (array64 aPtr aWs ⋆ (array64 work2nPtr rWs ⋆ Rest)) m := fperm% hm
  ⟨⟨_, h⟩, ⟨_, h⟩⟩

private theorem lane_splatV4 (x : BitVec 64) (l : Fin 4) :
    lane 2 (((x, x), (x, x)) : Val (Ty.vec 2 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hl => exact absurd hl (Nat.not_lt.mpr (Nat.le_add_left 4 _))

private theorem primalResColInnerInv_stepVec4 {P : UnifiedProb} {β : RVec P.p}
    {j nnz k : Nat} {xjWs rW aW : List (BitVec 64)} {bBit : BitVec 64}
    {vbj vp vr' va' : Val (Ty.vec 2 f64)}
    (hj : j < P.p) (hk : k + 4 ≤ P.n) (hxjL : xjWs.length = P.n)
    (hCol : PrimalResColInnerInv P β j nnz k rW aW)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hj⟩)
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
  refine ⟨splice_vec4_len hrL hk, splice_vec4_len haL hk, fun idx => ?_⟩
  rw [array64_splice_vecF64_getD (d := 2) (hrL.symm ▸ hk) (hrL.symm ▸ idx.isLt),
    array64_splice_vecF64_getD (d := 2) (haL.symm ▸ hk) (haL.symm ▸ idx.isLt)]
  by_cases hmid : k ≤ idx.val ∧ idx.val < k + 4
  · simp only [hmid, and_self, ↓reduceIte]
    let l : Fin 4 := ⟨idx.val - k, Nat.sub_lt_left_of_lt_add hmid.1 (Nat.add_comm k 4 ▸ hmid.2)⟩
    have hidxEq : k + l.val = idx.val := Nat.add_sub_of_le hmid.1
    have hprev := hrows idx
    have hnot : ¬(idx.val < k) := Nat.not_lt.mpr hmid.1
    simp only [hnot, ↓reduceIte] at hprev
    have hp := vecFloatRel2_lane UnpackedFloat.mul 2 _ vbj vp hpRel l.val
    have hr := vecFloatRel2_lane UnpackedFloat.sub 2 _ vp vr' hrRel l.val
    have ha := vecFloatRel2_lane UnpackedFloat.add 2 _ _ va' haRel l.val
    rw [lane_vecF64OfList_slice (d := 2) (hxjL.symm ▸ hk) l.isLt, hvbj l, hidxEq] at hp
    rw [lane_vecF64OfList_slice (d := 2) (hrL.symm ▸ hk) l.isLt, hidxEq] at hr
    rw [lane_vecF64OfList_slice (d := 2) (haL.symm ▸ hk) l.isLt, vecF64Map_lane, hidxEq] at ha
    have hstep := primalResRowState_step hprev hp hr ha
    have hxEq : xjWs.getD idx.val 0#64 = xjWs[idx.val]'(hxjL.symm ▸ idx.isLt) :=
      (getElem_eq_getD xjWs 0#64 (hxjL.symm ▸ idx.isLt) rfl).symm
    rw [hxEq, hxjGet idx.val idx.isLt, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj, rat_sub_add]
    exact hstep
  · simp only [hmid, ↓reduceIte]
    have hprev := hrows idx
    by_cases hlt : idx.val < k
    · have hlt4 : idx.val < k + 4 := Nat.lt_of_lt_of_le hlt (Nat.le_add_right k 4)
      simp only [hlt, hlt4, ↓reduceIte] at hprev ⊢; exact hprev
    · have hnot4 : ¬(idx.val < k + 4) := fun h => hmid ⟨Nat.not_lt.mp hlt, h⟩
      simp only [hlt, hnot4, ↓reduceIte] at hprev ⊢; exact hprev

private theorem normSq_eq_of_dim {n m : Nat} (heq : n = m) {f : RVec n} {g : RVec m}
    (hfg : ∀ i : Nat, (hn : i < n) → (hm : i < m) → f ⟨i, hn⟩ = g ⟨i, hm⟩) :
    normSq f = normSq g := by
  subst heq
  unfold normSq
  refine finSum_congr fun i => ?_
  rw [hfg i.val i.isLt i.isLt]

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
    (hm : (dsOutArr outPtr outS ⋆ Rfit) m) :
    DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m := by
  rw [← hRfit] at hm
  dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, dsProbArr, dsOutArr, dsGrpMem,
    DsPfMem] at hm ⊢
  fperm hm

private theorem dsPfMem_to_out {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenDsOutStruct} {R Rfit : Mem 64 → Prop} {m : Mem 64}
    (hRfit : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R) = Rfit)
    (hm : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (dsOutArr outPtr outS ⋆ Rfit) m := by
  rw [← hRfit]
  dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, dsProbArr, dsOutArr, dsGrpMem,
    DsPfMem] at hm ⊢
  fperm hm

private theorem dsPfMem_rejoin_w2n {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenDsOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hrL : rWs.length = ps.n.toNat)
    (haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * ps.n.toNat) = aPtr)
    (hm : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr (rWs ++ aWs) ⋆ BwenDsOutMem outPtr outS ⋆ R) m := by
  dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
    BwenDsOutStruct.toWords]
  dsimp only [DsPfMem] at hm
  rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
  fperm hm

private theorem ds_pf_fail_err_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {outPtr err : BitVec 64} {outS : BwenDsOutStruct} {Rfit : Mem 64 → Prop} {m : Mem 64}
    (hm : (dsOutArr outPtr outS ⋆ Rfit) m)
    (hQ : ∀ m', (dsOutArr outPtr { outS with errCode := err } ⋆ Rfit) m' → Q (ivPInfBits, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var outPtr, .imm 160#64, ())) fun p =>
        .store (t := i64) (.imm err) (.var p.1)
          (.let_ (Op.mk (.bitcast i64 f64 rfl) (.imm ivPInfBits, ())) fun q =>
            .ret (.var q.1, ()))) m := by
  refine head_wp_add rfl rfl ?_
  have ⟨hok, hm'⟩ := store_array64 (xs := outS.toWords) (i := 20) err (Nat.lt_succ_self 20) hm
  refine ⟨hok, ?_⟩
  refine head_wp_bitcast_i64_f64 rfl ?_
  exact head_wp_ret rfl (hQ _ hm')

private theorem ds_pf_fail_err_jnz_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {outPtr err : BitVec 64} {outS : BwenDsOutStruct} {Rfit : Mem 64 → Prop} {m : Mem 64}
    {tBr : Expr Val Cont [f64]}
    (hm : (dsOutArr outPtr outS ⋆ Rfit) m)
    (hQ : ∀ m', (dsOutArr outPtr { outS with errCode := err } ⋆ Rfit) m' → Q (ivPInfBits, ()) m') :
    wp Γ Q X
      (.jnz (.var false) tBr
        (.let_ (Op.mk (.add i64) (.var outPtr, .imm 160#64, ())) fun p =>
          .store (t := i64) (.imm err) (.var p.1)
            (.let_ (Op.mk (.bitcast i64 f64 rfl) (.imm ivPInfBits, ())) fun q =>
              .ret (.var q.1, ())))) m :=
  head_wp_jnz rfl (fun h => absurd h Bool.false_ne_true) (fun _ => ds_pf_fail_err_wp hm hQ)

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
  delta dsPfFitNzSub
  let rVec : RVec ps.n.toNat := fun i => f64ValRat (rWs3.getD i.val 0#64)
  let aVec : RVec ps.n.toNat := fun i => f64ValRat (aWs3.getD i.val 0#64)
  have hm41out := dsPfMem_to_out rfl hm41
  clear hm41
  generalize hRnz : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
    array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R) = Rnz at hm41out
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
        apply hJ () m4
        exact ds_pf_fail_err_wp hm41out fun m' hm' =>
          hFail0 { out1 with errCode := bwenErrPrimalNonfin } m' hme1 (dsPfMem_of_out hRnz hm')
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
            have hkfExact := uitofp64_exact_lt_2_53 (nnz.toNat + 1) hnnzLe52
            have hnnzExact := uitofp64_exact_lt_2_53 nnz.toNat (Nat.lt_of_succ_lt hnnzLe52)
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
              dsPfMem_split_tmp (dsPfMem_of_out hRnz hm41out), fun _ hmR => dsPf_view_a_a hmR,
              haL3, haL3, hn58, fun ok2 s2 a2Raw m5 hmDot2 hok2 => ?_⟩)
          let out2 : BwenDsOutStruct := { out1 with tmp_lo := s2, tmp_hi := a2Raw }
          have hme2 : DsOutMetaEq out2 out0 := hme1
          have hm5out := dsPfMem_to_out hRnz (dsPfMem_join_tmp hmDot2)
          clear hmDot2 hm41out
          cases ok2
          · exact ds_pf_fail_err_jnz_wp hm5out fun m' hm' =>
              hFail0 { out2 with errCode := bwenErrPrimalNonfin } m' hme2
                (dsPfMem_of_out hRnz hm')
          obtain ⟨_, _, _, _, _, hA2Bd⟩ := hok2 rfl
          sym =>
            fsteps; fcall hAddHi; rename_i sumA hsumA
            fsteps; fcall hMulHi; rename_i a2Hi ha2Hi
            fsteps; fcall hSqrtHi; rename_i rNormHi hrNormHi
            fsteps; fcall hSqrtHi; rename_i aNormHi haNormHi
            fsteps; fcall hMulHi; rename_i caNorm hcaNorm
            fsteps; fcall hSqrtHi; rename_i sqrtNHi hsqrtNHi
            fsteps; fcall hMulHi; rename_i snEta hsnEta
            fsteps; fcall hAddHi; rename_i errNormHi herrNormHi
            fsteps; fcall hMulHi; rename_i rErr hrErr
            fsteps; fcall hMulHi; rename_i crossHi hcrossHi
            fsteps; fcall hMulHi; rename_i err2Hi herr2Hi
            fsteps; fcall hAddHi; rename_i ceSum hceSum
            fsteps; fcall hAddHi; rename_i r2Fin hr2Fin
            fsteps
            tactic =>
              refine ⟨fun hr2FinF P hVal => ?_, out2, hme2, dsPfMem_of_out hRnz hm5out⟩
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
                  (P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) ⟨i.val, hPn ▸ i.isLt⟩).abs ≤
                    (rVec i).abs + (f64ValRat coeffHi * aVec i + f64ValRat etaTermHi) := fun i =>
                primalResRowState_rump_vec_err hnnzPos hnnzMax
                  (primalResRowState_at_full hOutP ⟨i.val, hPn ▸ i.isLt⟩) hCoeffs
                  (hBothFin i).1 (hBothFin i).2 hcoeffF hetaTermF
              have h0i : Fin ps.n.toNat := ⟨0, hn1⟩
              have hc0 := (hRowAll h0i).2.1
              have ht0 := (hRowAll h0i).2.2.1
              have hsqrtNSq' : (ps.n.toNat : Rat) ≤ ratSq (f64ValRat sqrtNHi) := by
                rwa [hnfExact.2] at hsqrtNSq
              have hcross2 : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤
                  f64ValRat crossHi := by
                change f64ValRat 0x4000000000000000#64 * f64ValRat rErr ≤
                  f64ValRat crossHi at hcrossLe
                rw [f64ValRat_two] at hcrossLe
                exact Rat.le_trans
                  (Rat.mul_le_mul_of_nonneg_left hrErrLe (by decide : (0 : Rat) ≤ 2)) hcrossLe
              have hResEq : normSq (P.res (fun c => f64ValRat (betaWs.getD c.val 0#64))) =
                  normSq (fun i : Fin ps.n.toNat =>
                    P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) ⟨i.val, hPn ▸ i.isLt⟩) :=
                normSq_eq_of_dim hPn.symm (fun _ _ _ => rfl)
              have hbd := primalFit_vec_bound hr2BaseBd ha2HiBd hc0 ht0
                (fun i => ⟨(hRowAll i).1, (hRowAll i).2.2.2⟩)
                hrNorm0 hrNormSq haNorm0 haNormSq hsqrtN0 hsqrtNSq'
                (Rat.le_trans (rat_add_le_add hcaLe hsnLe) herrNormLe)
                hcross2 (by unfold ratSq; exact herr2Le)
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
  delta dsPfFitZSub
  let rVec : RVec ps.n.toNat := fun i => f64ValRat (rWs3.getD i.val 0#64)
  have hmR : (array64 work2nPtr rWs3 ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 aPtr aWs3 ⋆
        BwenDsOutMem outPtr out1 ⋆ R)) m4 := by
    dsimp only [DsPfMem] at hm41
    dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem, BwenDsOutStruct.toWords]
    fperm hm41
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
              sym => fsteps; tactic =>
                exact ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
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
                have hziR : zi.toNat < rWs3.length := hrL3.symm ▸ hziLt
                refine ⟨rfl, hzi1Le, fun i hi => ?_⟩
                rw [hzi1] at hi
                by_cases hik : i.val = zi.toNat
                · have hgr : rWs3[zi.toNat]'hziR = rWs3.getD i.val 0#64 :=
                    getElem_eq_getD rWs3 0#64 hziR hik.symm
                  have hcf : fcmpLeaf .ne .d (rWs3[zi.toNat]'hziR) 0#64 = false := by
                    assumption
                  by_cases hv0 : rVec i = 0
                  · exact hv0
                  · exfalso
                    have h1 := (fcmpLeaf_ne_zero_iff (hBothFin i).1).mpr hv0
                    rw [hgr] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
                · exact hziInv i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik)
            · tactic =>
                have hziNot : ¬zi.toNat < ps.n.toNat := by assumption
                have hziEq : zi.toNat = ps.n.toNat := nat_eq_of_le_not_lt hziLe hziNot
                exact ⟨rfl, fun _ i => hziInv i (hziEq.symm ▸ i.isLt)⟩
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
            dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
              BwenDsOutStruct.toWords] at hmR
            dsimp only [DsPfMem]; fperm hmR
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
            let hi' : Fin ps.n.toNat := ⟨i.val, hPn.symm ▸ i.isLt⟩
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
  delta dsPfFitJoinSub
  have hm4out := dsPfMem_to_out rfl hm41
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
          have hmJout := dsPfMem_to_out rfl hmJ
          clear hmJ
          generalize hRfit : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R) = Rfit at hmJout
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i fitHi hFitHi
            fstep; fstep; fstep; fstep
            · fsteps_nogrp
              tactic =>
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
                exact ds_pf_fail_err_wp hmJout fun m' hm' =>
                  hFail0 { outJ with errCode := bwenErrPrimalNonfin } m' hmeJ
                    (dsPfMem_of_out hRfit hm'))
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
              exact Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
            have hnnzLe52 : nnz.toNat + 1 < 2 ^ 53 := Nat.lt_trans hnnzMax (by decide)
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
  delta dsPfFitSub
  have hn1 : 1 ≤ ps.n.toNat := hMeta.1
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hnLt64 : ps.n.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hnM (by decide)
  have hn58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hnM (by decide)
  have hnnzMax : nnz.toNat + 1 < 2 ^ 51 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hnnzLeP hpM) 1) (by decide)
  have hnfExact := uitofp64_exact_lt_2_53 ps.n.toNat (Nat.lt_of_le_of_lt hnM (by decide))
  have hm4out := dsPfMem_to_out rfl hm4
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
          exact ds_pf_fail_err_wp hm4out fun m' hm' =>
            hFail0 { out0 with errCode := bwenErrPrimalNonfin } m' (dsOutMetaEq_refl out0)
              (dsPfMem_of_out hRpre hm'))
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
                      exact ds_pf_fail_err_wp hm4out fun m' hm' =>
                        hFail0 { out0 with errCode := bwenErrPrimalNonfin } m'
                          (dsOutMetaEq_refl out0) (dsPfMem_of_out hRpre hm'))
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
                                  exact ds_pf_fail_err_wp hm4out fun m' hm' =>
                                    hFail0 { out0 with errCode := bwenErrPrimalNonfin } m'
                                      (dsOutMetaEq_refl out0) (dsPfMem_of_out hRpre hm'))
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
                                        change f64ValRat (f64OfInt (ps.n.toNat : Int)) *
                                          f64ValRat 1#64 ≤ f64ValRat nEtaNum at hnEtaLe
                                        rw [hnfExact.2, f64ValRat_ivEta] at hnEtaLe
                                        have he12 : eta64 ≤ 2 * eta64 := by
                                          have h := Rat.mul_le_mul_of_nonneg_right
                                            (by decide : (1 : Rat) ≤ 2) (Rat.le_of_lt eta64_pos)
                                          rwa [Rat.one_mul] at h
                                        have hetaN' : ((ps.n.toNat : Rat) * eta64) /
                                            f64ValRat nDenLo ≤ f64ValRat etaN :=
                                          Rat.le_trans (rat_div_le_div_of_nonneg_right
                                            (Rat.le_trans
                                              (Rat.mul_le_mul_of_nonneg_left he12
                                                Rat.natCast_nonneg) hnEtaLe)
                                            hnDenPos) hetaNLe
                                        have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
                                          Rat.le_trans (rat_div_nonneg (by decide) honeMcPos) hinvLe
                                        exact ⟨nuHi, nDenLo, nCoeffHi, oneMcLo, hnuLe, hnDenLe,
                                          hnDenPos, hnCoeffLe, hetaN', honeMcLe, honeMcPos, hinvLe,
                                          hinvNN⟩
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
                                        pb betaWs rWs3 aWs3 out1 R m4 := dsPfMem_join_tmp hmDot1
                                      clear hmDot1 hm4out
                                      cases ok1
                                      · exact ds_pf_fail_err_jnz_wp (dsPfMem_to_out hRpre hm41)
                                          fun m' hm' =>
                                            hFail0 { out1 with errCode := bwenErrPrimalNonfin } m'
                                              (dsOutMetaEq_refl out0) (dsPfMem_of_out hRpre hm')
                                      obtain ⟨_, _, _, hBothFin, _, hR2Bd⟩ := hok1 rfl
                                      have hme1 : DsOutMetaEq out1 out0 := dsOutMetaEq_refl out0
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
  delta dsPfResSub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnLt64 : ps.n.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hnM (by decide)
  have hpLt64 : ps.p.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hpM (by decide)
  obtain ⟨R_l3, hRl3Def⟩ : ∃ R_l3 : Mem 64 → Prop,
      R_l3 = (array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        dsGrpMem ps pb ⋆ dsOutArr outPtr out0 ⋆ R) := ⟨_, rfl⟩
  have hmL3 : (dsProbArr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := by
    dsimp only [DsPfMem] at hml; rw [hRl3Def]; fperm hml
  clear hml
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j3, nnz, ()) m3 =>
      j3.toNat ≤ ps.p.toNat ∧ nnz.toNat ≤ j3.toNat ∧
      ∃ rWs3 aWs3 : List (BitVec 64),
        rWs3.length = ps.n.toNat ∧ aWs3.length = ps.n.toNat ∧
        (∀ (P : UnifiedProb), ValidatedProb ps pb P →
          PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
            j3.toNat nnz.toNat rWs3 aWs3) ∧
        (dsProbArr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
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
        have hjLt3 : j3.toNat < ps.p.toNat := by assumption
        have hjB : j3.toNat < betaWs.length := hbetaL.symm ▸ hjLt3
        obtain ⟨hj1, hj1Le, hjMeas⟩ := bv64_measure_sub1 hjLt3 hpLt64
        have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64)) (m' : Mem 64),
            nnz'.toNat ≤ j3.toNat + 1 →
            rWs'.length = ps.n.toNat → aWs'.length = ps.n.toNat →
            (∀ (P : UnifiedProb), ValidatedProb ps pb P →
              PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
                (j3.toNat + 1) nnz'.toNat rWs' aWs') →
            (dsProbArr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
              array64 work2nPtr rWs' ⋆ array64 aPtr aWs' ⋆ R_l3) m' →
            J (nnz', ()) m' := by
          intro nnz' rWs' aWs' m' hnnzN hr' ha' hOutNext hmNext
          apply hJ (nnz', ()) m'
          sym =>
            fsteps
            · tactic => exact hjMeas
            · tactic =>
                exact ⟨hj1Le, hj1.symm ▸ hnnzN, rWs', aWs', hr', ha',
                  fun P hVal => hj1.symm ▸ hOutNext P hVal, hmNext⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · -- Branch `bj != 0.0`: `v4f64` loop (`while k < n4`) + scalar tail (`while k < n`)
            ftactic =>
              have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 :=
                (bv64_measure_sub1 (Nat.lt_of_le_of_lt hnnzLe3 hjLt3) hpLt64).1
              have hn4Eq : (ps.n.toNat &&& 18446744073709551612) = ps.n.toNat - ps.n.toNat % 4 :=
                bv64_and_not_pow2_sub1_toNat 2 (by decide) ps.n
              let n4 := ps.n.toNat - ps.n.toNat % 4
              let xjOff : Nat := j3.toNat * ps.n.toNat
              have hxjMul : (j3 * ps.n).toNat = xjOff := by
                rw [BitVec.toNat_mul]
                exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
                  (Nat.mul_le_mul (Nat.le_trans hjLe3 hpM) hnM) (by decide))
              have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j3 * ps.n) * 8#64 :=
                (addr_mul8 ps.pX (j3 * ps.n) xjOff hxjMul).symm
              have hxjBound : xjOff + ps.n.toNat ≤ pb.xWs.length := by
                dsimp only [xjOff]
                have h1 : (j3.toNat + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                  Nat.mul_le_mul_right ps.n.toNat hjLt3
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat, ← hxL] at h1
                exact h1
              obtain ⟨xjWs, hxjWsDef⟩ : ∃ xjWs : List (BitVec 64),
                  xjWs = (pb.xWs.drop xjOff).take ps.n.toNat := ⟨_, rfl⟩
              have hxjWsL : xjWs.length = ps.n.toNat := by
                rw [hxjWsDef, List.length_take, List.length_drop,
                  Nat.min_eq_left (Nat.le_sub_of_add_le' hxjBound)]
              obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop,
                  Rxj = (array64 ps.pX (pb.xWs.take xjOff) ⋆
                    array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + ps.n.toNat)))
                      (pb.xWs.drop (xjOff + ps.n.toNat))) := ⟨_, rfl⟩
              have hSliceEq : array64 ps.pX pb.xWs =
                  (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆ Rxj) := by
                rw [hxjWsDef, hRxjDef,
                  array64_slice_out ps.pX pb.xWs xjOff ps.n.toNat hxjBound, hxjAddr]
              obtain ⟨R_in, hRinDef⟩ : ∃ R_in : Mem 64 → Prop,
                  R_in = (dsProbArr probPtr ps ⋆ Rxj ⋆ array64 betaPtr betaWs ⋆ R_l3) := ⟨_, rfl⟩
              have hmIn0 : (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆
                  array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 := by
                rw [hSliceEq] at hm3; rw [hRinDef]; fperm hm3
              clear hm3
              generalize hxjPtrDef : ps.pX + (j3 * ps.n) * 8#64 = xjPtr at hSliceEq hmIn0 ⊢
              have hxjGet : ∀ (P : UnifiedProb) (hVal : ValidatedProb ps pb P)
                  (idx : Nat) (hi : idx < P.n),
                    f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hVal.1.symm ▸ hi)) =
                      P.X ⟨idx, hi⟩ ⟨j3.toNat, hVal.2.1 ▸ hjLt3⟩ := by
                intro P hVal idx hi
                have hPn := hVal.1; have hPp := hVal.2.1
                have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hidxS : idx < ps.n.toNat := hPn.symm ▸ hi
                have hget : xjWs[idx]'(hxjWsL.symm ▸ hidxS) =
                    pb.xWs.getD (j3.toNat * P.n + idx) 0#64 := by
                  simp only [hxjWsDef, xjOff, List.getElem_take, List.getElem_drop]
                  rw [← hPn]
                  exact getElem_eq_getD pb.xWs 0#64
                    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidxS _) hxjBound) rfl
                rw [hget]; exact (hX ⟨idx, hi⟩ ⟨j3.toNat, hPp ▸ hjLt3⟩).2
              have hgbj : ∀ (P : UnifiedProb) (hVal : ValidatedProb ps pb P),
                  f64ValRat (betaWs[j3.toNat]'hjB) =
                    (fun c : Fin P.p => f64ValRat (betaWs.getD c.val 0#64))
                      ⟨j3.toNat, hVal.2.1 ▸ hjLt3⟩ := fun P hVal => by
                dsimp only; rw [getElem_eq_getD betaWs 0#64 hjB rfl]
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
              have hkMul : k.toNat = 4 * (k.toNat / 4) := nat_eq_mul_div_of_mod_zero hkMod4
              have hn4Mul : (ps.n.toNat &&& 18446744073709551612) = 4 * (ps.n.toNat / 4) := by
                rw [hn4Eq]; exact Nat.sub_eq_of_eq_add (Nat.div_add_mod ps.n.toNat 4).symm
              have hn4Bound : 4 * (ps.n.toNat / 4) ≤ ps.n.toNat := Nat.mul_div_le ps.n.toNat 4
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hkLt : k.toNat < n4 := by dsimp only [n4]; rw [← hn4Eq]; assumption
                    exact (bv64_measure_sub4 hkLt hkMod4 hnLt64).2.2.1
                · tactic =>
                    rename_i p0 hp0 r0 hr0 _ pr0 hpr0 _ a0 ha0 _ pa0 hpa0 _ hmFin
                    have hkLt : k.toNat < n4 := by dsimp only [n4]; rw [← hn4Eq]; assumption
                    obtain ⟨hk4, hk3Lt, _, hk4Le, hk4Mod⟩ := bv64_measure_sub4 hkLt hkMod4 hnLt64
                    have hStep : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                        PrimalResColInnerInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
                          j3.toNat nnz.toNat (k + 4#64).toNat pr0 pa0 := fun P hVal => by
                      have hPn := hVal.1; have hPp := hVal.2.1
                      have hS := primalResColInnerInv_stepVec4 (P := P)
                        (hPp ▸ hjLt3) (hPn ▸ hk3Lt) (hxjWsL.trans hPn) (hCol P hVal)
                        (hxjGet P hVal) (hgbj P hVal)
                        (lane_splatV4 (betaWs[j3.toNat]'hjB)) hp0 hr0 ha0
                      rw [← hpr0, ← hpa0] at hS; exact hk4.symm ▸ hS
                    exact ⟨hk4Le, hk4Mod, pr0, pa0, hpr0 ▸ splice_vec4_len hrWL hk3Lt,
                      hpa0 ▸ splice_vec4_len haWL hk3Lt, hStep, fperm% hmFin⟩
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
                        sym => fsteps; tactic =>
                          exact ⟨Nat.le_trans hkLe (Nat.sub_le ps.n.toNat _),
                            rW, aW, hrWL, haWL, hCol, hm3a⟩)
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
                            by rw [List.length_set, hrWtL], by rw [List.length_set, haWtL],
                            fun P hVal => ?_, fperm% hmFin⟩
                          have hPn := hVal.1; have hPp := hVal.2.1
                          have hS1 := primalResColInnerInv_step1 (P := P)
                            (hPp ▸ hjLt3) (hPn ▸ hktLt) (hColT P hVal)
                            (hxjGet P hVal kt.toNat (hPn ▸ hktLt))
                            (hgbj P hVal) hpk hrk hak
                          exact hkt1.symm ▸ hS1
                      · tactic =>
                          have hktNot : ¬kt.toNat < ps.n.toNat := by assumption
                          have hktEq : kt.toNat = ps.n.toNat := nat_eq_of_le_not_lt hktLe hktNot
                          have hmBack : (dsProbArr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                              array64 betaPtr betaWs ⋆ array64 work2nPtr rWt ⋆
                              array64 aPtr aWt ⋆ R_l3) m3b := by
                            rw [hSliceEq]; rw [hRinDef] at hm3b; fperm hm3b
                          exact hJcolOk (nnz + 1#64) rWt aWt m3b
                            (hnnz1.symm ▸ Nat.add_le_add_right hnnzLe3 1) hrWtL haWtL
                            (fun P hVal => by
                              have hPn := hVal.1; have hPp := hVal.2.1
                              have hDone := primalResOuterInv_of_col_done (P := P)
                                (hPp ▸ hjLt3) hnnzLe3 ((hktEq.trans hPn) ▸ hColT P hVal)
                              exact hnnz1.symm ▸ hDone) hmBack
          · -- Branch `bj == 0.0`
            tactic =>
              have hbjF : f64IsFinite (betaWs.getD j3.toNat 0#64) = true :=
                (hAllCols j3.toNat hjLt3).2.1
              have hgb : betaWs[j3.toNat]'hjB = betaWs.getD j3.toNat 0#64 :=
                getElem_eq_getD betaWs 0#64 hjB rfl
              have hbj0 : f64ValRat (betaWs.getD j3.toNat 0#64) = 0 := by
                by_cases h0 : f64ValRat (betaWs.getD j3.toNat 0#64) = 0
                · exact h0
                · exfalso
                  have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
                  have hcf : fcmpLeaf .ne .d (betaWs[j3.toNat]'hjB) 0#64 = false := by
                    assumption
                  rw [hgb] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
              exact hJcolOk nnz rWs3 aWs3 m3 (Nat.le_succ_of_le hnnzLe3) hrL3 haL3
                (fun P hVal =>
                  primalResOuterInv_step_zero (P := P) (hVal.2.1 ▸ hjLt3) (hOut3 P hVal) hbj0) hm3
    · -- Exit Loop 3 (`j3 = p`): hand off to `ds_pf_fit_wp`
      ftactic =>
        have hj3Eq : j3.toNat = ps.p.toNat := nat_eq_of_le_not_lt hjLe3 (by assumption)
        have hm4 : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3 :=
          by
          rw [hRl3Def] at hm3; dsimp only [DsPfMem] at hm3 ⊢; fperm hm3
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
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hyL : pb.yWs.length = ps.n.toNat := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnLt64 : ps.n.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hnM (by decide)
  have hpLt64 : ps.p.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hpM (by decide)
  have h2nLe : ps.n.toNat ≤ w2nWs.length :=
    hw2nL.symm ▸ (Nat.two_mul ps.n.toNat).symm ▸ Nat.le_add_right _ _
  let rWs0 : List (BitVec 64) := w2nWs.take ps.n.toNat
  let aWs0 : List (BitVec 64) := w2nWs.drop ps.n.toNat
  have hrWs0L : rWs0.length = ps.n.toNat := List.length_take_of_le h2nLe
  have haWs0L : aWs0.length = ps.n.toNat := by
    rw [List.length_drop, hw2nL, Nat.two_mul, Nat.add_sub_cancel_left]
  have hmUnf0 : DsPfMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb
      betaWs rWs0 aWs0 out0 R mem := by
    dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
      BwenDsOutStruct.toWords] at hm
    rw [array64_split_at work2nPtr w2nWs ps.n.toNat h2nLe,
      (addr_mul8 work2nPtr ps.n ps.n.toNat rfl).symm] at hm
    dsimp only [DsPfMem, dsProbArr, dsOutArr, dsGrpMem, rWs0, aWs0]; fperm hm
  clear hm
  dsimp only [DsPfMem, dsProbArr, dsOutArr, dsGrpMem] at hmUnf0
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
          Q (ivPInfBits, ()) m' := fun rWs aWs outS m' hrL haL hme hm' =>
        hQ ivPInfBits (rWs ++ aWs) outS m' (by rw [List.length_append, hrL, haL, Nat.two_mul]) hme
          (dsPfMem_rejoin_w2n hrL haPtrEq hm')
          (fun h => by rw [f64IsFinite_pinf] at h; cases h)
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
          Q (fitHi, ()) m' := fun fitHi rWs aWs outS m' hrL haL hme hm' hres =>
        hQ fitHi (rWs ++ aWs) outS m' (by rw [List.length_append, hrL, haL, Nat.two_mul]) hme
          (dsPfMem_rejoin_w2n hrL haPtrEq hm') hres
      -- Loop 1: `bwen_ds_validate_col_meta(prob, j, beta[j])`
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => j.toNat ≤ ps.p.toNat ∧
          ∀ k : Nat, k < j.toNat →
            ValidatedColMeta pb k ∧ ColBoxFeas pb k (betaWs.getD k 0#64))
        (fun (j, ()) => ps.p.toNat - j.toNat)
        (fun J1 hJ1 => by
          sym => fsteps; tactic =>
            exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
        (fun J1 (j, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hjLe, hCols⟩
      sym =>
        fsteps_nogrp
        · -- Call `bwen_ds_validate_col_meta`
          ftactic =>
            have hjLt : j.toNat < ps.p.toNat := by assumption
            have hjB : j.toNat < betaWs.length := hbetaL.symm ▸ hjLt
            have hmP : (ProbMem probPtr ps pb ⋆
                (array64 betaPtr betaWs ⋆ array64 work2nPtr rWs0 ⋆ array64 aPtr aWs0 ⋆
                 BwenDsOutMem outPtr out0 ⋆ R)) mem := by
              dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                BwenDsOutStruct.toWords]
              fperm hmUnf0
            refine head_wp_call (vs := (probPtr, j, betaWs[j.toNat]'hjB, ())) rfl
              (hValCol _ mem _ X ⟨ps, pb, _, hmP, hMeta, hjLt, fun ok hok => ?_⟩)
            cases ok
            · exact ds_pf_fail_err_jnz_wp (dsPfMem_to_out rfl hmUnf0) fun m' hm' =>
                hRetFail rWs0 aWs0 { out0 with errCode := bwenErrPrimalInfeas } m'
                  hrWs0L haWs0L (dsOutMetaEq_refl out0) (dsPfMem_of_out rfl hm')
            · sym =>
                fsteps_nogrp
                · tactic => exact (bv64_measure_sub1 hjLt hpLt64).2.2
                · tactic =>
                    obtain ⟨hj1, hj1Le, _⟩ := bv64_measure_sub1 hjLt hpLt64
                    refine ⟨hj1Le, fun k hk => ?_⟩
                    rw [hj1] at hk
                    by_cases hkj : k < j.toNat
                    · exact hCols k hkj
                    · obtain rfl : k = j.toNat := nat_eq_of_lt_succ_not_lt hk hkj
                      have h := hok rfl
                      rwa [getElem_eq_getD betaWs 0#64 hjB rfl] at h
        · -- Loop 2: `r_hat[i] = y[i]`, `abs_hat[i] = iv_abs(y[i])`
          ftactic =>
            have hjEq : j.toNat = ps.p.toNat := nat_eq_of_le_not_lt hjLe (by assumption)
            have hAllCols : ∀ k : Nat, k < ps.p.toNat →
                ValidatedColMeta pb k ∧ ColBoxFeas pb k (betaWs.getD k 0#64) :=
              fun k hk => hCols k (hjEq.symm ▸ hk)
            obtain ⟨R_l2, hRl2Def⟩ : ∃ R_l2 : Mem 64 → Prop,
                R_l2 = (array64 ps.pX pb.xWs ⋆
                  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                  dsGrpMem ps pb ⋆ array64 betaPtr betaWs ⋆ dsOutArr outPtr out0 ⋆ R) := ⟨_, rfl⟩
            have hmL2 : (dsProbArr probPtr ps ⋆ array64 ps.pY pb.yWs ⋆
                array64 work2nPtr rWs0 ⋆ array64 aPtr aWs0 ⋆ R_l2) mem := by
              rw [hRl2Def]; dsimp only [dsProbArr, dsOutArr, dsGrpMem]; fperm hmUnf0
            clear hmUnf0
            dsimp only [dsProbArr] at hmL2
            refine wp_loop_inv_mu (ts := [i64])
              (fun (i, ()) m2 => i.toNat ≤ ps.n.toNat ∧
                ∃ rW aW : List (BitVec 64),
                  rW.length = ps.n.toNat ∧ aW.length = ps.n.toNat ∧
                  (∀ k : Nat, k < i.toNat →
                    rW.getD k 0#64 = pb.yWs.getD k 0#64 ∧
                    aW.getD k 0#64 = (pb.yWs.getD k 0#64 &&& ivAbsMask)) ∧
                  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
                      ps.pGroupKind, ps.pGroupW] ⋆ array64 ps.pY pb.yWs ⋆
                    array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_l2) m2)
              (fun (i, ()) => ps.n.toNat - i.toNat)
              (fun J2 hJ2 => by
                sym => fsteps; tactic =>
                  exact ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L,
                    fun _ h => absurd h (Nat.not_lt_zero _), hmL2⟩)
              (fun J2 (i, ()) m2 hinv2 ih2 => ?_)
            clear hmL2
            rcases hinv2 with ⟨hiLe, rW, aW, hrWL, haWL, hInit, hm2⟩
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hiLt : i.toNat < ps.n.toNat := by assumption
                  exact (bv64_measure_sub1 hiLt hnLt64).2.2
              · tactic =>
                  have hiLt : i.toNat < ps.n.toNat := by assumption
                  obtain ⟨hi1, hi1Le, _⟩ := bv64_measure_sub1 hiLt hnLt64
                  have hiY : i.toNat < pb.yWs.length := hyL.symm ▸ hiLt
                  let yi := pb.yWs[i.toNat]'hiY
                  refine ⟨hi1Le, rW.set i.toNat yi, aW.set i.toNat (yi &&& ivAbsMask),
                    by rw [List.length_set, hrWL], by rw [List.length_set, haWL],
                    fun k hk => ?_, ?_⟩
                  · rw [hi1] at hk
                    by_cases hki : k < i.toNat
                    · rw [getD_set_ne rW i.toNat k yi 0#64 (Nat.ne_of_lt hki),
                        getD_set_ne aW i.toNat k (yi &&& ivAbsMask) 0#64 (Nat.ne_of_lt hki)]
                      exact hInit k hki
                    · obtain rfl : k = i.toNat := nat_eq_of_lt_succ_not_lt hk hki
                      rw [getD0_set_self rW i.toNat yi (hrWL.symm ▸ hiLt),
                        getD0_set_self aW i.toNat (yi &&& ivAbsMask) (haWL.symm ▸ hiLt)]
                      have hgy : yi = pb.yWs.getD i.toNat 0#64 := getElem_eq_getD _ 0#64 hiY rfl
                      exact ⟨hgy, by rw [hgy]⟩
                  · dsimp only [yi, ivAbsMask]; framecalc
              · ftactic =>
                  have hiEq : i.toNat = ps.n.toNat := nat_eq_of_le_not_lt hiLe (by assumption)
                  have hm2Full : DsPfMem probPtr betaPtr work2nPtr aPtr outPtr ps pb
                      betaWs rW aW out0 R m2 := by
                    rw [hRl2Def] at hm2
                    dsimp only [DsPfMem, dsProbArr, dsOutArr, dsGrpMem] at hm2 ⊢
                    fperm hm2
                  have hInitAll : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                      PrimalResOuterInv P (fun c => f64ValRat (betaWs.getD c.val 0#64))
                        0 0 rW aW := fun P hVal => by
                    have hPn := hVal.1
                    have hY := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    exact primalResOuterInv_of_init (hrWL.trans hPn) (haWL.trans hPn)
                      (fun k => (hY k).2) (fun k => hInit k.val (hiEq.symm ▸ hPn.symm ▸ k.isLt))
                  fsplit_wp (ds_pf_res_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
                    hMeta hbetaL hAllCols hrWL haWL hInitAll hm2Full hRetFail hRetOk)

#assert_std3 bwen_ds_primal_fit_hi_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.PrimalFit
