/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.PrimalUpperBase
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.PrimalUpper`: Verified WP Proof for `bwen_primal_upper` (`<= std3`)

Verifies `bwen_primal_upper` (`bwen_checker.h:321-465`) with zero `sorry`:
1. Reusable per-row Rump residual accumulation invariant (`PrimalResRowState`,
   `primalResRowState_init`, `primalResRowState_step`, `primalResRowState_zero_eq`,
   `primalResRowState_rump_upper`, `primalResRowState_rump_lower`) and 4-way unrolled + tail
   column accumulation lemmas (`PrimalResOuterInv`, `PrimalResColInnerInv`) shared with
   `Solver/PrimalLower.lean`.
2. Pure box-feasibility, Rump fit-term, and block-regularizer upper-bound step lemmas.
3. Full FrameCalc WP theorem `bwen_primal_upper_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

open PrimalUpperBase

private c0_subexpr! puColTier1Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT]

private c0_subexpr! puColTier2Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! puColTier3Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private abbrev PuCore (probPtr betaPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆ R

private theorem puMem_split_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (cell64 (outPtr + 32#64) outS.tmp_lo ⋆ cell64 (outPtr + 40#64) outS.tmp_hi ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
          array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
          PuCore probPtr betaPtr ps pb betaWs R))) m := by
  have hm1 : (BwenCertOutMem outPtr outS ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ PuCore probPtr betaPtr ps pb betaWs R)) m := by
    unfold PuMem at hm; unfold BwenCertOutMem BwenCertOutStruct.toWords PuCore; exact fperm% hm
  rw [bwenCertOutMem_split_tmp] at hm1; exact fperm% hm1

private theorem puMem_join_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {lo' hi' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
          array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
          PuCore probPtr betaPtr ps pb betaWs R))) m) :
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
      { outS with tmp_lo := lo', tmp_hi := hi' } R m := by
  have hm1 : (BwenCertOutMem outPtr { outS with tmp_lo := lo', tmp_hi := hi' } ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ PuCore probPtr betaPtr ps pb betaWs R)) m := by
    rw [← bwenCertOutMem_join_tmp outPtr outS lo' hi']; exact fperm% hm
  unfold BwenCertOutMem BwenCertOutStruct.toWords PuCore at hm1; unfold PuMem; exact fperm% hm1

private theorem puMem_view_r_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 work2nPtr rWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 aPtr aWs ⋆ Rest, sep_cast hm (by fperm)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by fperm)⟩⟩

private theorem puMem_view_a_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 aPtr aWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by fperm)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by fperm)⟩⟩

private theorem pu_normSq_dim {n n' : Nat} (heq : n' = n) (ws : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (ws.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (ws.getD i.val 0#64)) := by
  subst heq; rfl

private theorem pu_fit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 nnz : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hOutFull : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
      P.p nnz.toNat rWs3 aWs3)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
          P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
      Q (true, ()) m') :
    wp Γ Q X (puFitSub probPtr betaPtr work2nPtr outPtr ps.n aPtr j3 nnz) m3 := by
  unfold puFitSub
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnLt64 : P.n < 2 ^ 64 := nat_dim_lt_pow64 P.hn.2
  have hnnzLeP : nnz.toNat ≤ P.p := hOutFull.2.1
  have hrL3 : rWs3.length = P.n := hOutFull.2.2.1
  have haL3 : aWs3.length = P.n := hOutFull.2.2.2.1
  have hnnzMax : nnz.toNat + 1 < 2 ^ 51 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hnnzLeP P.hp.2) 1) (by decide)
  have hnfExact := uitofp64_exact_lt_2_53 P.n (Nat.lt_of_le_of_lt P.hn.2 (by decide))
  fsteps_straight; refine wp_call_mulHi hMulHi fun nuHi hnuHi => ?_; fsteps_straight
  refine wp_call_subLo hSubLo fun nDenLo hnDenLo => ?_; fsteps_straight
  apply wp_unroll_group; intro Jnf1 hJnf1
  have hNonfin1 : Jnf1 () m3 := hJnf1 () m3 <| by
    fsteps_straight; refine wp_pu_st_out_err hm4 rfl fun _ hm1 => ?_
    fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
    fsteps_straight; exact hRetFalse rWs3 aWs3 out0 3#64 _ hrL3 haL3 hm2
  clear hJnf1; fsteps_straight
  fguard => hnDenFinB _; rotate_left 1; · fsteps_straight; exact hNonfin1
  fsteps_straight; fguard => hnDenPosB _; rotate_left 1; · fsteps_straight; exact hNonfin1
  clear hNonfin1; fsteps_straight
  refine wp_call_divHi hDivHi fun nCoeffHi hnCoeffHi => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun nEtaNum hnEtaNum => ?_; fsteps_straight
  refine wp_call_divHi hDivHi fun etaN hetaN => ?_; fsteps_straight
  refine wp_call_subLo hSubLo fun oneMcLo honeMcLo => ?_; fsteps_straight
  apply wp_unroll_group; intro Jnf2 hJnf2
  have hNonfin2 : Jnf2 () m3 := hJnf2 () m3 <| by
    fsteps_straight; refine wp_pu_st_out_err hm4 rfl fun _ hm1 => ?_
    fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
    fsteps_straight; exact hRetFalse rWs3 aWs3 out0 3#64 _ hrL3 haL3 hm2
  clear hJnf2; fsteps_straight
  fguard => honeMcFinB _; rotate_left 1; · fsteps_straight; exact hNonfin2
  fsteps_straight; fguard => honeMcPosB _; rotate_left 1; · fsteps_straight; exact hNonfin2
  clear hNonfin2; fsteps_straight
  refine wp_call_divHi hDivHi fun inv1mcHi hinv1mcHi => ?_; fsteps_straight
  apply wp_unroll_group; intro Jnf3 hJnf3
  have hNonfin3 : Jnf3 () m3 := hJnf3 () m3 <| by
    fsteps_straight; refine wp_pu_st_out_err hm4 rfl fun _ hm1 => ?_
    fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
    fsteps_straight; exact hRetFalse rWs3 aWs3 out0 3#64 _ hrL3 haL3 hm2
  clear hJnf3; fsteps_straight
  fguard => hinvFinB _; rotate_left 1; · fsteps_straight; exact hNonfin3
  fsteps_straight; fguard => hetaNFinB _; rotate_left 1; · fsteps_straight; exact hNonfin3
  clear hNonfin3
  have hnDenF : f64IsFinite nDenLo = true := (f64IsFinite_iff_expMask nDenLo).mpr hnDenFinB
  have hnDenPos : 0 < f64ValRat nDenLo := (fcmpLeaf_gt_zero_iff hnDenF).mp hnDenPosB
  have honeMcF : f64IsFinite oneMcLo = true := (f64IsFinite_iff_expMask oneMcLo).mpr honeMcFinB
  have honeMcPos : 0 < f64ValRat oneMcLo := (fcmpLeaf_gt_zero_iff honeMcF).mp honeMcPosB
  have hinvF : f64IsFinite inv1mcHi = true := (f64IsFinite_iff_expMask inv1mcHi).mpr hinvFinB
  have hetaNF : f64IsFinite etaN = true := (f64IsFinite_iff_expMask etaN).mpr hetaNFinB
  have hNormCtx : PuNormCtx P.n etaN inv1mcHi := by
    obtain ⟨_, hnuF, hnDenLe⟩ := hnDenLo hnDenF
    obtain ⟨_, _, hnuLe⟩ := hnuHi hnuF
    obtain ⟨_, _, honeMcLe⟩ := honeMcLo honeMcF
    obtain ⟨_, _, _, hinvLe⟩ := hinv1mcHi hinvF
    obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hetaN hetaNF
    obtain ⟨_, _, hnEtaLe⟩ := hnEtaNum hnEtaF
    obtain ⟨_, _, _, hnCoeffLe⟩ := hnCoeffHi (honeMcLo honeMcF).2.1
    change f64ValRat (f64OfInt (ps.n.toNat : Int)) *
      f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat nuHi at hnuLe
    rw [hPn, hnfExact.2, f64ValRat_u64] at hnuLe
    change f64ValRat nDenLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat nuHi at hnDenLe
    rw [f64ValRat_one] at hnDenLe
    change f64ValRat oneMcLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat nCoeffHi at honeMcLe
    rw [f64ValRat_one] at honeMcLe
    change f64ValRat 0x3FF0000000000000#64 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi at hinvLe
    rw [f64ValRat_one] at hinvLe
    change f64ValRat (f64OfInt (ps.n.toNat : Int)) * f64ValRat 1#64 ≤ f64ValRat nEtaNum at hnEtaLe
    rw [hPn, hnfExact.2, f64ValRat_ivEta] at hnEtaLe
    have h12 : eta64 ≤ 2 * eta64 := by
      have h := rat_add_le_left eta64 (Rat.le_of_lt eta64_pos)
      rw [Rat.add_zero] at h
      rwa [show eta64 + eta64 = 2 * eta64 by
        rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1, Rat.add_mul, Rat.one_mul]] at h
    have hEtaLe : (P.n : Rat) * eta64 ≤ f64ValRat nEtaNum :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h12 Rat.natCast_nonneg) hnEtaLe
    have hetaN' : ((P.n : Rat) * eta64) / f64ValRat nDenLo ≤ f64ValRat etaN :=
      Rat.le_trans (rat_div_le_div_of_nonneg_right hEtaLe hnDenPos) hetaNLe
    have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
      Rat.le_trans (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) honeMcPos) hinvLe
    exact ⟨nuHi, nDenLo, nCoeffHi, oneMcLo, hnuLe, hnDenLe, hnDenPos,
      hnCoeffLe, hetaN', honeMcLe, honeMcPos, hinvLe, hinvNN⟩
  fsteps_straight; refine head_wp_call
    (vs := (work2nPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
    (hDotNorm (work2nPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m3 _ X
      ⟨rWs3, aWs3, out0.tmp_lo, out0.tmp_hi, _,
      puMem_split_tmp hm4, fun _ hmR => puMem_view_r_a hmR,
      hPn.symm ▸ hrL3, hPn.symm ▸ haL3,
      Nat.lt_of_le_of_lt (hPn.symm ▸ P.hn.2) (by decide),
      fun ok1 s1 r2Raw m4 hmDot1 hok1 => ?_⟩)
  let out1 : BwenCertOutStruct := { out0 with tmp_lo := s1, tmp_hi := r2Raw }
  have hm41 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4 :=
    puMem_join_tmp hmDot1
  clear hmDot1 hm4
  dsimp only; fsteps_straight
  cases ok1
  · refine wp_jnz_f rfl ?_; fsteps_straight
    refine wp_pu_st_out_err hm41 rfl fun _ hm1 => ?_; fsteps_straight
    refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_; fsteps_straight
    exact hRetFalse rWs3 aWs3 out1 3#64 _ hrL3 haL3 hm2
  refine wp_jnz_t rfl ?_; fsteps_straight
  refine wp_pu_ld_out_tmpHi hm41 rfl ?_; fsteps_straight
  obtain ⟨_, hr2RawF, _, hBothFin, _, hR2Bd⟩ := hok1 rfl
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
  have hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq rVec).abs ≤
        (ratPow (1 + u64) d - 1) * normSq rVec + c_eta * eta64 := by
    obtain ⟨d, c, hd, hc, hbd⟩ := hR2Bd
    refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩; rwa [pu_normSq_dim hPn rWs3] at hbd
  have hBothFin' : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true :=
    fun i => hBothFin ⟨i.val, hPn.symm ▸ i.isLt⟩
  refine wp_join_group (ts := [f64])
    (fun (r2_hi, ()) mJoin =>
      (f64IsFinite r2_hi = true → rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi) ∧
      ∃ outJ : BwenCertOutStruct,
        PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin)
    (fun _ (r2_hi, ()) mJoin ⟨hr2Inv, outJ, hmJ⟩ => by
      fsplit_wp (pu_reg_wp hAddHi hMulHi hSqrtHi hVal hbetaL hrL3 haL3
        hBetaFin hBoxFeas hr2Inv hmJ
        (fun rWs aWs errC m' hr ha hm => hRetFalse rWs aWs outJ errC m' hr ha hm)
        (fun rWs aWs pHi m' hr ha hm hres => hRetTrue rWs aWs outJ pHi m' hr ha hm hres)))
    (fun Jr2 hJr2 => ?_)
  fsteps_straight; refine wp_jnz_split (fun hnnz0B => ?_) (fun hnnzNeB => ?_)
  · have hnnz0 : nnz.toNat = 0 := by rw [beq_iff_eq.mp hnnz0B]; rfl
    have hResEqR : ∀ i : Fin P.n, P.res β i = rVec i := fun i =>
      (primalResRowState_zero_eq
        (by have h := primalResRowState_at_full hOutFull i; rwa [hnnz0] at h)
        (hBothFin' i).1 (hBothFin' i).2).1.symm
    fsteps_straight; refine wp_join_same_eb (ts := [.bool])
      (fun xs => xs.1 = true → ∀ i : Fin P.n, rVec i = 0)
      (fun Jez hJez => ?_) (fun _ (exactZero, ()) hEz => ?_)
    · fsteps_straight
      fguard => _ _
      · fsteps_straight
        refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
          (fun x => x) (fun (ez, _, ()) mB => mB = m4 ∧ (ez = true → ∀ i : Fin P.n, rVec i = 0))
          (fun x => x) (fun (zi, ()) => P.n - zi.toNat)
          (fun (zi, ()) mL => mL = m4 ∧ zi.toNat ≤ P.n ∧
            ∀ i : Fin P.n, i.val < zi.toNat → rVec i = 0)
          (fun _ _ _ ⟨hmB, hB⟩ => by subst hmB; fsteps_straight; exact hJez _ hB)
          (fun _ Jb (zi, ()) mL hBrk ihz ⟨hmL, hziLe, hziInv⟩ => ?_)
          (fun _ _ _ hInit => by
            fsteps_straight
            exact hInit _ _ ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
        subst hmL; fsteps_straight
        fguard => hziLt0 hziGe0
        · have hziLt : zi.toNat < P.n := hPn ▸ hziLt0
          have hm41u := hm41; dsimp only [PuMem] at hm41u
          fsteps_straight
          refine wp_ld (ldF work2nPtr zi.toNat (a8 _ zi) (fperm% hm41u) (hrL3.symm ▸ hziLt)) ?_
          fsteps_straight; fguard => _ hcf
          · fsteps_straight; exact hBrk _ _ ⟨rfl, fun h => nomatch h⟩
          · fsteps_straight
            obtain ⟨hzi1, hzi1Le, hziDec⟩ := bv64_measure_sub1 hziLt hPnLt64
            refine ihz (zi + 1, ()) mL hziDec ⟨rfl, hzi1Le, fun i hi => ?_⟩
            rw [hzi1] at hi
            by_cases hik : i.val = zi.toNat
            · have hgr := getElem_eq_getD rWs3 0#64 (hrL3.symm ▸ hziLt) hik.symm
              by_cases hv0 : rVec i = 0
              · exact hv0
              · exfalso
                have h1 := (fcmpLeaf_ne_zero_iff (hBothFin' i).1).mpr hv0
                rw [hgr] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
            · exact hziInv i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik)
        · fsteps_straight
          have hziEq : zi.toNat = P.n := Nat.le_antisymm hziLe (hPn ▸ hziGe0)
          exact hBrk _ _ ⟨rfl, fun _ i => hziInv i (hziEq.symm ▸ i.isLt)⟩
      · fsteps_straight; exact hJez (false, ()) (fun h => nomatch h)
    · dsimp only [Blocks.get] at *; fsteps_straight
      refine wp_join_same_eb (ts := [f64])
        (fun xs => f64IsFinite xs.1 = true →
          rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat xs.1)
        (fun Jr2z hJr2z => ?_)
        (fun _ (r2Out, ()) hr2z => by
          dsimp only [Blocks.get] at *; fsteps_straight
          exact hJr2 (r2Out, ()) m4 ⟨hr2z, out1, hm41⟩)
      fsteps_straight; fguard => hezT _
      · fsteps_straight
        exact hJr2z (0#64, ()) fun _ => primalFit_exactZero_bound (fun i => by
          rw [hResEqR i]; exact hEz hezT i)
      · fsteps_straight
        refine wp_call_addHi hAddHi fun sumR hsumR => ?_; fsteps_straight
        refine wp_call_mulHi hMulHi fun r2Out hr2Out => ?_; fsteps_straight
        refine hJr2z (r2Out, ()) fun hr2F => ?_
        obtain ⟨_, hsumF, hmulLe⟩ := hr2Out hr2F
        obtain ⟨_, _, hsumLe⟩ := hsumR hsumF
        have hbd := pu_normSq_le hNormCtx hR2Bd' hsumLe hmulLe
        rw [rangeSum_full]
        have hEq : finSum (fun k : Fin P.n => ratSq (P.res β k)) = normSq rVec :=
          finSum_congr fun k => by rw [hResEqR k]
        rw [hEq]; exact hbd
  · fsteps_straight
    refine wp_call_addHi hAddHi fun sumR hsumR => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun r2Base hr2Base => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun kuHi hkuHi => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun twoKuHi h2kuHi => ?_; fsteps_straight
    refine wp_call_subLo hSubLo fun denomLo hdenLo => ?_; fsteps_straight
    apply wp_unroll_group; intro Jnf4 hJnf4
    have hNonfin4 : Jnf4 () m4 := hJnf4 () m4 <| by
      fsteps_straight; refine wp_pu_st_out_err hm41 rfl fun _ hm1 => ?_
      fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
      fsteps_straight; exact hRetFalse rWs3 aWs3 out1 3#64 _ hrL3 haL3 hm2
    clear hJnf4; fsteps_straight
    fguard => hdenFinB _; rotate_left 1; · fsteps_straight; exact hNonfin4
    fsteps_straight; fguard => hdenPosB _; rotate_left 1; · fsteps_straight; exact hNonfin4
    clear hNonfin4; fsteps_straight
    refine wp_call_divHi hDivHi fun coeffHi hcoeffHi => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun etaTermHi hetaTermHi => ?_; fsteps_straight
    have hdenF : f64IsFinite denomLo = true := (f64IsFinite_iff_expMask denomLo).mpr hdenFinB
    have hdenPos : 0 < f64ValRat denomLo := (fcmpLeaf_gt_zero_iff hdenF).mp hdenPosB
    have hnnzLt53 : nnz.toNat < 2 ^ 53 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hnnzLeP P.hp.2) (by decide)
    have hnnz1Lt53 : nnz.toNat + 1 < 2 ^ 53 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hnnzLeP P.hp.2) 1) (by decide)
    have hnnz1Eq : (nnz + 1#64).toNat = nnz.toNat + 1 :=
      bv64_add1_toNat nnz (Nat.lt_of_lt_of_le hnnz1Lt53 (by decide))
    have hCoeffs : PrimalRumpCoeffs nnz.toNat coeffHi etaTermHi := by
      obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
      obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
      obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
      have hkfExact := uitofp64_exact_lt_2_53 (nnz.toNat + 1) hnnz1Lt53
      have hnnzExact := uitofp64_exact_lt_2_53 nnz.toNat hnnzLt53
      change f64ValRat denomLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat twoKuHi at hdenLe
      change f64ValRat 0x4000000000000000#64 * f64ValRat kuHi ≤ f64ValRat twoKuHi at h2kuLe
      rw [f64ValRat_one] at hdenLe; rw [f64ValRat_two] at h2kuLe
      change f64ValRat (f64OfInt ((nnz + 1#64).toNat : Int)) *
        f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat kuHi at hkuLe
      rw [hnnz1Eq, hkfExact.2, f64ValRat_u64] at hkuLe
      intro _
      refine ⟨kuHi, twoKuHi, denomLo, hdenPos, hkuLe, h2kuLe, hdenLe,
        fun hcF => (hcoeffHi hcF).2.2.2, fun heF => ?_⟩
      have heLe := (hetaTermHi heF).2.2
      change f64ValRat (f64OfInt (nnz.toNat : Int)) * f64ValRat 1#64 ≤ f64ValRat etaTermHi at heLe
      rw [hnnzExact.2, f64ValRat_ivEta] at heLe; exact heLe
    refine head_wp_call
      (vs := (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
      (hDotNorm (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m4 _ X
        ⟨aWs3, aWs3, out1.tmp_lo, out1.tmp_hi, _,
        puMem_split_tmp hm41, fun _ hmR => puMem_view_a_a hmR,
        hPn.symm ▸ haL3, hPn.symm ▸ haL3,
        Nat.lt_of_le_of_lt (hPn.symm ▸ P.hn.2) (by decide),
        fun ok2 s2 a2Raw m5 hmDot2 hok2 => ?_⟩)
    let out2 : BwenCertOutStruct := { out1 with tmp_lo := s2, tmp_hi := a2Raw }
    have hm5 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out2 R m5 :=
      puMem_join_tmp hmDot2
    clear hmDot2 hm41
    dsimp only; fsteps_straight
    cases ok2
    · refine wp_jnz_f rfl ?_; fsteps_straight
      refine wp_pu_st_out_err hm5 rfl fun _ hm1 => ?_; fsteps_straight
      refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_; fsteps_straight
      exact hRetFalse rWs3 aWs3 out2 3#64 _ hrL3 haL3 hm2
    refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_pu_ld_out_tmpHi hm5 rfl ?_; fsteps_straight
    obtain ⟨_, _, _, _, _, hA2Bd⟩ := hok2 rfl
    have hA2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat a2Raw - normSq aVec).abs ≤
          (ratPow (1 + u64) d - 1) * normSq aVec + c_eta * eta64 := by
      obtain ⟨d, c, hd, hc, hbd⟩ := hA2Bd
      refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩; rwa [pu_normSq_dim hPn aWs3] at hbd
    refine wp_call_addHi hAddHi fun sumA hsumA => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun a2Hi ha2Hi => ?_; fsteps_straight
    refine wp_call_sqrtHi hSqrtHi fun rNormHi hrNormHi => ?_; fsteps_straight
    refine wp_call_sqrtHi hSqrtHi fun aNormHi haNormHi => ?_; fsteps_straight
    refine wp_call_sqrtHi hSqrtHi fun sqrtNHi hsqrtNHi => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun caNorm hcaNorm => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun snEta hsnEta => ?_; fsteps_straight
    refine wp_call_addHi hAddHi fun errNormHi herrNormHi => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun rErr hrErr => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun crossHi hcrossHi => ?_; fsteps_straight
    refine wp_call_mulHi hMulHi fun err2Hi herr2Hi => ?_; fsteps_straight
    refine wp_call_addHi hAddHi fun ceSum hceSum => ?_; fsteps_straight
    refine wp_call_addHi hAddHi fun r2Fin hr2Fin => ?_; fsteps_straight
    refine hJr2 (r2Fin, ()) m5 ⟨fun hr2FinF => ?_, out2, hm5⟩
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
    have hr2BaseBd := pu_normSq_le hNormCtx hR2Bd' hsumRLe hr2BaseMul
    have ha2HiBd := pu_normSq_le hNormCtx hA2Bd' hsumALe ha2HiMul
    have hnnzPos : 1 ≤ nnz.toNat :=
      Nat.pos_of_ne_zero fun h =>
        Bool.false_ne_true (hnnzNeB.symm.trans (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h)))
    have hRowAll : ∀ i : Fin P.n,
        0 ≤ aVec i ∧ 0 ≤ f64ValRat coeffHi ∧ 0 ≤ f64ValRat etaTermHi ∧
        (P.res β i).abs ≤ (rVec i).abs + (f64ValRat coeffHi * aVec i + f64ValRat etaTermHi) :=
      fun i => primalResRowState_rump_vec_err hnnzPos hnnzMax
        (primalResRowState_at_full hOutFull i) hCoeffs
        (hBothFin' i).1 (hBothFin' i).2 hcoeffF hetaTermF
    have h0i : Fin P.n := ⟨0, P.hn.1⟩
    have hsqrtNSq' : (P.n : Rat) ≤ ratSq (f64ValRat sqrtNHi) := by
      change f64ValRat (f64OfInt (ps.n.toNat : Int)) ≤ _ at hsqrtNSq
      rwa [hPn, hnfExact.2] at hsqrtNSq
    have hcross2 : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤ f64ValRat crossHi := by
      change f64ValRat 0x4000000000000000#64 * f64ValRat rErr ≤ f64ValRat crossHi at hcrossLe
      rw [f64ValRat_two] at hcrossLe
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrErrLe (by decide : (0 : Rat) ≤ 2))
        hcrossLe
    exact primalFit_vec_bound hr2BaseBd ha2HiBd (hRowAll h0i).2.1 (hRowAll h0i).2.2.1
      (fun i => ⟨(hRowAll i).1, (hRowAll i).2.2.2⟩)
      hrNorm0 hrNormSq haNorm0 haNormSq hsqrtN0 hsqrtNSq'
      (Rat.le_trans (rat_add_le_add hcaLe hsnLe) herrNormLe) hcross2 herr2Le
      (Rat.le_trans (rat_add_le_left (f64ValRat r2Base) hceLe) hTotLe)

private theorem pu_col_tier1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64) (_hn256 : 256 ≤ P.n)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hCol0 : PrimalResColInnerInv P β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier1Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  unfold puColTier1Sub; let n16 := P.n - P.n % 16; let n8 := P.n - P.n % 8
  have hw : 8 * 2 ^ 3 ≤ 2 ^ 64 := by decide
  have hn16 : (n &&& ~~~15#64).toNat = n16 := by
    dsimp only [n16]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8 : (n &&& ~~~7#64).toNat = n8 := by
    dsimp only [n8]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  fsteps_straight; refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n16 ∧ k.toNat % 16 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n16 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod16, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1; fguard => hkLt0 hkGe0
  · have hkLt : k.toNat < n16 := hn16 ▸ hkLt0
    have hk16Le : k.toNat + 16 ≤ n16 := nat_mul_step_le hkMod16 hkLt
    have hk16Pn : k.toNat + 16 ≤ P.n := Nat.le_trans hk16Le (Nat.sub_le _ _)
    have hk8Pn : k.toNat + 8 ≤ P.n :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) k.toNat) hk16Pn
    have hk88Pn : k.toNat + 8 + 8 ≤ P.n := (Nat.add_assoc k.toNat 8 8).symm ▸ hk16Pn
    have hk16 : (k + 16#64).toNat = k.toNat + 16 := bv64_add_small hk16Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV (d := 3) xjPtr k.toNat (a8 _ k) (fperm% hm3a) (hxjWsL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV (d := 3) work2nPtr k.toNat (a8 _ k) (fperm% hm3a) (hrWL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV (d := 3) work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3a) (hrWL.symm ▸ hk8Pn) hw
      fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV (d := 3) aPtr k.toNat (a8 _ k) (fperm% hmR0) (haWL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV (d := 3) aPtr k.toNat a0 (a8 _ k) (fperm% hmR0) (haWL.symm ▸ hk8Pn) hw
      fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColInnerInv_stepVec (d := 3) hjLt3 hk8Pn hxjWsL hCol
      hxjGet hgbj (lane_splatV8 bj) hp0 hr0 ha0
    have hr1L := hS0.1; have ha1L := hS0.2.1
    refine wp_ld (ldV (d := 3) xjPtr (k.toNat + 8) (a8o _ k 8) (fperm% hmA0)
      (hxjWsL.symm ▸ hk88Pn) hw) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldV (d := 3) work2nPtr (k.toNat + 8) (a8o _ k 8) (fperm% hmA0)
      (hr1L.symm ▸ hk88Pn) hw) ?_
    fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stV (d := 3) work2nPtr (k.toNat + 8) r1 (a8o _ k 8) (fperm% hmA0)
      (hr1L.symm ▸ hk88Pn) hw fun _ hmR1 => ?_; fsteps_straight
    refine wp_ld (ldV (d := 3) aPtr (k.toNat + 8) (a8o _ k 8) (fperm% hmR1)
      (ha1L.symm ▸ hk88Pn) hw) ?_
    fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stV (d := 3) aPtr (k.toNat + 8) a1 (a8o _ k 8) (fperm% hmR1)
      (ha1L.symm ▸ hk88Pn) hw fun _ hmA1 => ?_; fsteps_straight
    have hS1 := primalResColInnerInv_stepVec (d := 3) hjLt3 hk88Pn hxjWsL hS0
      hxjGet hgbj (lane_splatV8 bj) hp1 hr1 ha1
    exact ih3a (k + 16#64, ()) _
      (by dsimp only; rw [hk16]; exact nat_sub_step_lt (by decide : 0 < 16) hkLt)
      ⟨hk16.symm ▸ hk16Le, hk16.symm ▸ nat_add_mod_zero hkMod16, _, _,
        (hk16.trans (Nat.add_assoc k.toNat 8 8).symm).symm ▸ hS1, fperm% hmA1⟩
  · fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (k, ()) m3b => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
        ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
      (fun (k, ()) => n8 - k.toNat)
      (fun J3b hJ3b => by
        fsteps_straight; exact hJ3b _ _ ⟨Nat.le_trans hkLe (nat_mod_sub_le_half (s := 8)),
          nat_mod_of_mul2 (s := 8) hkMod16, rW, aW, hCol, hm3a⟩)
      (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
    clear hm3a; rcases hinv3b with ⟨hkLe2, hkMod8, rW2, aW2, hCol2, hm3b⟩
    have hrW2L := hCol2.1; have haW2L := hCol2.2.1; fguard => hkLt20 hkGe20
    · have hkLt : k.toNat < n8 := hn8 ▸ hkLt20
      have hk8Le : k.toNat + 8 ≤ n8 := nat_mul_step_le hkMod8 hkLt
      have hk8Pn : k.toNat + 8 ≤ P.n := Nat.le_trans hk8Le (Nat.sub_le _ _)
      have hk8 : (k + 8#64).toNat = k.toNat + 8 := bv64_add_small hk8Pn hPnLt64
      fsteps_straight
      refine wp_ld (ldV (d := 3) xjPtr k.toNat (a8 _ k) (fperm% hm3b) (hxjWsL.symm ▸ hk8Pn) hw) ?_
      fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
      refine wp_ld (ldV (d := 3) work2nPtr k.toNat (a8 _ k) (fperm% hm3b)
        (hrW2L.symm ▸ hk8Pn) hw) ?_
      fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
      refine stV (d := 3) work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3b) (hrW2L.symm ▸ hk8Pn) hw
        fun _ hmR0 => ?_; fsteps_straight
      refine wp_ld (ldV (d := 3) aPtr k.toNat (a8 _ k) (fperm% hmR0) (haW2L.symm ▸ hk8Pn) hw) ?_
      fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
      refine stV (d := 3) aPtr k.toNat a0 (a8 _ k) (fperm% hmR0) (haW2L.symm ▸ hk8Pn) hw
        fun _ hmA0 => ?_; fsteps_straight
      have hS0 := primalResColInnerInv_stepVec (d := 3) hjLt3 hk8Pn hxjWsL hCol2
        hxjGet hgbj (lane_splatV8 bj) hp0 hr0 ha0
      exact ih3b (k + 8#64, ()) _
        (by dsimp only; rw [hk8]; exact nat_sub_step_lt (by decide : 0 < 8) hkLt)
        ⟨hk8.symm ▸ hk8Le, hk8.symm ▸ nat_add_mod_zero hkMod8, _, _, hk8.symm ▸ hS0, fperm% hmA0⟩
    · fsteps_straight; exact hJtail k rW2 aW2 m3b (Nat.le_trans hkLe2 (Nat.sub_le _ _)) hCol2 hm3b

private theorem pu_col_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64) (_hn128 : 128 ≤ P.n)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hCol0 : PrimalResColInnerInv P β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier2Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  unfold puColTier2Sub; let n8 := P.n - P.n % 8; let n4 := P.n - P.n % 4
  have hw : 8 * 2 ^ 2 ≤ 2 ^ 64 := by decide
  have hn8 : (n &&& ~~~7#64).toNat = n8 := by
    dsimp only [n8]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4 : (n &&& ~~~3#64).toNat = n4 := by
    dsimp only [n4]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  fsteps_straight; refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n8 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod8, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1; fguard => hkLt0 hkGe0
  · have hkLt : k.toNat < n8 := hn8 ▸ hkLt0
    have hk8Le : k.toNat + 8 ≤ n8 := nat_mul_step_le hkMod8 hkLt
    have hk8Pn : k.toNat + 8 ≤ P.n := Nat.le_trans hk8Le (Nat.sub_le _ _)
    have hk4Pn : k.toNat + 4 ≤ P.n :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) k.toNat) hk8Pn
    have hk44Pn : k.toNat + 4 + 4 ≤ P.n := (Nat.add_assoc k.toNat 4 4).symm ▸ hk8Pn
    have hk8 : (k + 8#64).toNat = k.toNat + 8 := bv64_add_small hk8Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV (d := 2) xjPtr k.toNat (a8 _ k) (fperm% hm3a) (hxjWsL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV (d := 2) work2nPtr k.toNat (a8 _ k) (fperm% hm3a) (hrWL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV (d := 2) work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3a) (hrWL.symm ▸ hk4Pn) hw
      fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV (d := 2) aPtr k.toNat (a8 _ k) (fperm% hmR0) (haWL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV (d := 2) aPtr k.toNat a0 (a8 _ k) (fperm% hmR0) (haWL.symm ▸ hk4Pn) hw
      fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColInnerInv_stepVec (d := 2) hjLt3 hk4Pn hxjWsL hCol
      hxjGet hgbj (lane_splatV4 bj) hp0 hr0 ha0
    have hr1L := hS0.1; have ha1L := hS0.2.1
    refine wp_ld (ldV (d := 2) xjPtr (k.toNat + 4) (a8o _ k 4) (fperm% hmA0)
      (hxjWsL.symm ▸ hk44Pn) hw) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldV (d := 2) work2nPtr (k.toNat + 4) (a8o _ k 4) (fperm% hmA0)
      (hr1L.symm ▸ hk44Pn) hw) ?_
    fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stV (d := 2) work2nPtr (k.toNat + 4) r1 (a8o _ k 4) (fperm% hmA0)
      (hr1L.symm ▸ hk44Pn) hw fun _ hmR1 => ?_; fsteps_straight
    refine wp_ld (ldV (d := 2) aPtr (k.toNat + 4) (a8o _ k 4) (fperm% hmR1)
      (ha1L.symm ▸ hk44Pn) hw) ?_
    fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stV (d := 2) aPtr (k.toNat + 4) a1 (a8o _ k 4) (fperm% hmR1)
      (ha1L.symm ▸ hk44Pn) hw fun _ hmA1 => ?_; fsteps_straight
    have hS1 := primalResColInnerInv_stepVec (d := 2) hjLt3 hk44Pn hxjWsL hS0
      hxjGet hgbj (lane_splatV4 bj) hp1 hr1 ha1
    exact ih3a (k + 8#64, ()) _
      (by dsimp only; rw [hk8]; exact nat_sub_step_lt (by decide : 0 < 8) hkLt)
      ⟨hk8.symm ▸ hk8Le, hk8.symm ▸ nat_add_mod_zero hkMod8, _, _,
        (hk8.trans (Nat.add_assoc k.toNat 4 4).symm).symm ▸ hS1, fperm% hmA1⟩
  · fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (k, ()) m3b => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
        ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
      (fun (k, ()) => n4 - k.toNat)
      (fun J3b hJ3b => by
        fsteps_straight; exact hJ3b _ _ ⟨Nat.le_trans hkLe (nat_mod_sub_le_half (s := 4)),
          nat_mod_of_mul2 (s := 4) hkMod8, rW, aW, hCol, hm3a⟩)
      (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
    clear hm3a; rcases hinv3b with ⟨hkLe2, hkMod4, rW2, aW2, hCol2, hm3b⟩
    have hrW2L := hCol2.1; have haW2L := hCol2.2.1; fguard => hkLt20 hkGe20
    · have hkLt : k.toNat < n4 := hn4 ▸ hkLt20
      have hk4Le : k.toNat + 4 ≤ n4 := nat_mul_step_le hkMod4 hkLt
      have hk4Pn : k.toNat + 4 ≤ P.n := Nat.le_trans hk4Le (Nat.sub_le _ _)
      have hk4 : (k + 4#64).toNat = k.toNat + 4 := bv64_add_small hk4Pn hPnLt64
      fsteps_straight
      refine wp_ld (ldV (d := 2) xjPtr k.toNat (a8 _ k) (fperm% hm3b) (hxjWsL.symm ▸ hk4Pn) hw) ?_
      fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
      refine wp_ld (ldV (d := 2) work2nPtr k.toNat (a8 _ k) (fperm% hm3b)
        (hrW2L.symm ▸ hk4Pn) hw) ?_
      fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
      refine stV (d := 2) work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3b) (hrW2L.symm ▸ hk4Pn) hw
        fun _ hmR0 => ?_; fsteps_straight
      refine wp_ld (ldV (d := 2) aPtr k.toNat (a8 _ k) (fperm% hmR0) (haW2L.symm ▸ hk4Pn) hw) ?_
      fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
      refine stV (d := 2) aPtr k.toNat a0 (a8 _ k) (fperm% hmR0) (haW2L.symm ▸ hk4Pn) hw
        fun _ hmA0 => ?_; fsteps_straight
      have hS0 := primalResColInnerInv_stepVec (d := 2) hjLt3 hk4Pn hxjWsL hCol2
        hxjGet hgbj (lane_splatV4 bj) hp0 hr0 ha0
      exact ih3b (k + 4#64, ()) _
        (by dsimp only; rw [hk4]; exact nat_sub_step_lt (by decide : 0 < 4) hkLt)
        ⟨hk4.symm ▸ hk4Le, hk4.symm ▸ nat_add_mod_zero hkMod4, _, _, hk4.symm ▸ hS0, fperm% hmA0⟩
    · fsteps_straight; exact hJtail k rW2 aW2 m3b (Nat.le_trans hkLe2 (Nat.sub_le _ _)) hCol2 hm3b

private theorem pu_col_tier3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hCol0 : PrimalResColInnerInv P β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier3Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  unfold puColTier3Sub; let n4 := P.n - P.n % 4
  have hn4 : (n &&& ~~~3#64).toNat = n4 := by
    dsimp only [n4]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  fsteps_straight; refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n4 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod4, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1; fguard => hkLt0 hkGe0
  · have hkLt : k.toNat < n4 := hn4 ▸ hkLt0
    obtain ⟨hk4, hk3, hkDec, hk4Le, hk4Mod⟩ := bv64_measure_sub4 hkLt hkMod4 hPnLt64
    have hk0 := nat_lt3_0 hk3; have hk1 := nat_lt3_1 hk3; have hk2 := nat_lt3_2 hk3
    have h164 := Nat.lt_trans hk1 hPnLt64; have h264 := Nat.lt_trans hk2 hPnLt64
    have h364 := Nat.lt_trans hk3 hPnLt64
    fsteps_straight; refine wp_ld (ldF xjPtr k.toNat (a8 _ k) (fperm% hm3a) (hxjWsL.symm ▸ hk0)) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldF xjPtr (k.toNat + 1) (a8a _ k 1 h164) (fperm% hm3a) (hxjWsL.symm ▸ hk1)) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldF xjPtr (k.toNat + 2) (a8a _ k 2 h264) (fperm% hm3a) (hxjWsL.symm ▸ hk2)) ?_
    fsteps_straight; rename_i hp2; revert r hp2; intro p2 hp2
    refine wp_ld (ldF xjPtr (k.toNat + 3) (a8a _ k 3 h364) (fperm% hm3a) (hxjWsL.symm ▸ hk3)) ?_
    fsteps_straight; rename_i hp3; revert r hp3; intro p3 hp3
    refine wp_ld (ldF work2nPtr k.toNat (a8 _ k) (fperm% hm3a) (hrWL.symm ▸ hk0)) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stF work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3a) (hrWL.symm ▸ hk0) fun _ hmr0 => ?_
    fsteps_straight; have hr1L : (rW.set k.toNat r0).length = P.n := by rw [List.length_set, hrWL]
    refine wp_ld (ldF work2nPtr (k.toNat + 1) (a8a _ k 1 h164) (fperm% hmr0) (hr1L.symm ▸ hk1)) ?_
    fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stF work2nPtr (k.toNat + 1) r1 (a8a _ k 1 h164) (fperm% hmr0) (hr1L.symm ▸ hk1)
      fun _ hmr1 => ?_; fsteps_straight
    have hr2L : ((rW.set k.toNat r0).set (k.toNat + 1) r1).length = P.n := by
      rw [List.length_set, hr1L]
    refine wp_ld (ldF work2nPtr (k.toNat + 2) (a8a _ k 2 h264) (fperm% hmr1) (hr2L.symm ▸ hk2)) ?_
    fsteps_straight; rename_i hr2; revert r hr2; intro r2 hr2
    refine stF work2nPtr (k.toNat + 2) r2 (a8a _ k 2 h264) (fperm% hmr1) (hr2L.symm ▸ hk2)
      fun _ hmr2 => ?_; fsteps_straight
    have hr3L : (((rW.set k.toNat r0).set (k.toNat + 1) r1).set (k.toNat + 2) r2).length = P.n := by
      rw [List.length_set, hr2L]
    refine wp_ld (ldF work2nPtr (k.toNat + 3) (a8a _ k 3 h364) (fperm% hmr2) (hr3L.symm ▸ hk3)) ?_
    fsteps_straight; rename_i hr3; revert r hr3; intro r3 hr3
    refine stF work2nPtr (k.toNat + 3) r3 (a8a _ k 3 h364) (fperm% hmr2) (hr3L.symm ▸ hk3)
      fun _ hmr3 => ?_; fsteps_straight
    refine wp_ld (ldF aPtr k.toNat (a8 _ k) (fperm% hmr3) (haWL.symm ▸ hk0)) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stF aPtr k.toNat a0 (a8 _ k) (fperm% hmr3) (haWL.symm ▸ hk0) fun _ hma0 => ?_
    fsteps_straight; have ha1L : (aW.set k.toNat a0).length = P.n := by rw [List.length_set, haWL]
    refine wp_ld (ldF aPtr (k.toNat + 1) (a8a _ k 1 h164) (fperm% hma0) (ha1L.symm ▸ hk1)) ?_
    fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stF aPtr (k.toNat + 1) a1 (a8a _ k 1 h164) (fperm% hma0) (ha1L.symm ▸ hk1)
      fun _ hma1 => ?_; fsteps_straight
    have ha2L : ((aW.set k.toNat a0).set (k.toNat + 1) a1).length = P.n := by
      rw [List.length_set, ha1L]
    refine wp_ld (ldF aPtr (k.toNat + 2) (a8a _ k 2 h264) (fperm% hma1) (ha2L.symm ▸ hk2)) ?_
    fsteps_straight; rename_i ha2; revert r ha2; intro a2 ha2
    refine stF aPtr (k.toNat + 2) a2 (a8a _ k 2 h264) (fperm% hma1) (ha2L.symm ▸ hk2)
      fun _ hma2 => ?_; fsteps_straight
    have ha3L : (((aW.set k.toNat a0).set (k.toNat + 1) a1).set (k.toNat + 2) a2).length = P.n := by
      rw [List.length_set, ha2L]
    refine wp_ld (ldF aPtr (k.toNat + 3) (a8a _ k 3 h364) (fperm% hma2) (ha3L.symm ▸ hk3)) ?_
    fsteps_straight; rename_i ha3; revert r ha3; intro a3 ha3
    refine stF aPtr (k.toNat + 3) a3 (a8a _ k 3 h364) (fperm% hma2) (ha3L.symm ▸ hk3)
      fun _ hma3 => ?_; fsteps_straight
    have hStep4 := primalResColInnerInv_step4_pk hjLt3 hk3 hCol
      (hxjGet k.toNat hk0) (hxjGet (k.toNat + 1) hk1) (hxjGet (k.toNat + 2) hk2)
      (hxjGet (k.toNat + 3) hk3) hgbj hp0 hp1 hp2 hp3
      rfl rfl rfl rfl rfl rfl rfl rfl hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3
    exact ih3a (k + 4#64, ()) _ hkDec ⟨hk4Le, hk4Mod, _, _, hk4.symm ▸ hStep4, fperm% hma3⟩
  · fsteps_straight; exact hJtail k rW aW m3a (Nat.le_trans hkLe (Nat.sub_le _ _)) hCol hm3a

private theorem pu_res_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hInitAll : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64)) 0 0 rWs aWs)
    (hml : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
          P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
      Q (true, ()) m') :
    wp Γ Q X (puResSub probPtr betaPtr work2nPtr outPtr ps.n ps.p aPtr) ml := by
  unfold puResSub
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, hxL, _, _, _, _, _, _, _, hX, _, _, _, _⟩
  have hPnLt64 : P.n < 2 ^ 64 := nat_dim_lt_pow64 P.hn.2
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws
  let pHdr := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]
  let oHdr := array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode]
  obtain ⟨R_l3, hRl3Def⟩ : ∃ R_l3 : Mem 64 → Prop,
      R_l3 = (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ grpMem ⋆
        oHdr ⋆ R) := ⟨_, rfl⟩
  have hmL3 : (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := by
    dsimp only [PuMem] at hml; rw [hRl3Def]; dsimp only [grpMem, pHdr, oHdr]; exact fperm% hml
  clear hml
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j3, nnz, ()) m3 => ∃ rWs3 aWs3 : List (BitVec 64),
      PrimalResOuterInv P β j3.toNat nnz.toNat rWs3 aWs3 ∧
      (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_l3) m3)
    (fun (j3, _, ()) => P.p - j3.toNat)
    (fun J3 hJ3 => by fsteps_straight; exact hJ3 _ _ ⟨rWs, aWs, hInitAll, hmL3⟩)
    (fun J3 (j3, nnz, ()) m3 hinv3 ih3 => ?_)
  clear hmL3; rcases hinv3 with ⟨rWs3, aWs3, hOut3, hm3⟩
  have hjLe3 := hOut3.1; have hnnzLe3 := hOut3.2.1
  have hrL3 := hOut3.2.2.1; have haL3 := hOut3.2.2.2.1
  fguard => hjLt30 hjGe30
  · have hjLt3 : j3.toNat < P.p := hPp ▸ hjLt30
    have hjBeta : j3.toNat < betaWs.length := hbetaL.symm ▸ hjLt3
    fsteps_straight; refine wp_ld (ldF betaPtr j3.toNat (a8 _ j3) (fperm% hm3) hjBeta) ?_
    fsteps_straight; apply wp_unroll_group; intro Jcol hJcol
    have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64)) (m' : Mem 64),
        PrimalResOuterInv P β (j3.toNat + 1) nnz'.toNat rWs' aWs' →
        (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr rWs' ⋆ array64 aPtr aWs' ⋆ R_l3) m' → Jcol (nnz', ()) m' := by
      intro nnz' rWs' aWs' m' hOutNext hmNext
      apply hJcol (nnz', ()) m'; fsteps_straight
      have hj1 : (j3 + 1#64).toNat = j3.toNat + 1 := bv64_add1_max hjLt3 P.hp.2
      exact ih3 (j3 + 1#64, nnz', ()) m' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt3)
        ⟨rWs', aWs', hj1.symm ▸ hOutNext, hmNext⟩
    clear hJcol; fguard => _ hbjEq0
    · fsteps_straight
      have hmProb3 : (pHdr ⋆ _) m3 := fperm% hm3
      have hLdX : loadVal m3 i64 (probPtr + 24#64) = some ps.pX :=
        loadVal_array64 (i := 3) (by dsimp only [List.length]; decide) hmProb3
      refine wp_ld hLdX ?_; fsteps_straight
      have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 :=
        bv64_add1_max (Nat.lt_of_le_of_lt hnnzLe3 hjLt3) P.hp.2
      let xjOff : Nat := j3.toNat * P.n
      have hxjMul : (j3 * ps.n).toNat = xjOff := by
        rw [BitVec.toNat_mul, hPn]
        have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hjLt3) P.hp.2) P.hn.2
        exact Nat.mod_eq_of_lt
          (Nat.lt_of_le_of_lt h1 (by decide : bwenMaxDim * bwenMaxDim < 2 ^ 64))
      have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j3 * ps.n) * 8#64 :=
        (addr_mul8 ps.pX (j3 * ps.n) xjOff hxjMul).symm
      have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
        dsimp only [xjOff]
        have h1 : (j3.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt3
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; exact hxL.symm ▸ h1
      obtain ⟨xjWs, hxjWsDef⟩ : ∃ xjWs : List (BitVec 64),
          xjWs = (pb.xWs.drop xjOff).take P.n := ⟨_, rfl⟩
      have hxjWsL : xjWs.length = P.n := by
        rw [hxjWsDef, List.length_take, List.length_drop,
          Nat.min_eq_left (Nat.le_sub_of_add_le' hxjBound)]
      obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop,
          Rxj = (array64 ps.pX (pb.xWs.take xjOff) ⋆
            array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n)))
              (pb.xWs.drop (xjOff + P.n))) := ⟨_, rfl⟩
      have hSliceEq : array64 ps.pX pb.xWs =
          (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆ Rxj) := by
        rw [hxjWsDef, hRxjDef, array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
      obtain ⟨R_in, hRinDef⟩ : ∃ R_in : Mem 64 → Prop,
          R_in = (pHdr ⋆ Rxj ⋆ array64 betaPtr betaWs ⋆ R_l3) := ⟨_, rfl⟩
      have hmIn0 : (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆
          array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 := by
        rw [hSliceEq] at hm3; rw [hRinDef]; exact fperm% hm3
      clear hm3 hmProb3 hLdX
      generalize hxjPtrDef : ps.pX + (j3 * ps.n) * 8#64 = xjPtr at hSliceEq hmIn0 ⊢
      have hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
          f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩ :=
        fun idx hi => by
        have hget : xjWs[idx]'(hxjWsL.symm ▸ hi) = pb.xWs.getD (xjOff + idx) 0#64 := by
          simp only [hxjWsDef, List.getElem_take, List.getElem_drop]
          exact getElem_eq_getD pb.xWs 0#64
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi xjOff) hxjBound) rfl
        rw [hget]; exact (hX ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩).2
      have hgbj : f64ValRat (betaWs[j3.toNat]'hjBeta) = β ⟨j3.toNat, hjLt3⟩ := by
        rw [getElem_eq_getD betaWs 0#64 hjBeta rfl]
      apply wp_unroll_group; intro Jtail hJtail0
      have hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
          k.toNat ≤ P.n → PrimalResColInnerInv P β j3.toNat nnz.toNat k.toNat rW aW →
          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
          Jtail (k, ()) m' := by
        intro k0 rW0 aW0 m0 hk0Le hCol0 hm0
        apply hJtail0 (k0, ()) m0; fsteps_straight
        refine wp_loop_inv_mu (ts := [i64])
          (fun (kt, ()) m3b => kt.toNat ≤ P.n ∧ ∃ rWt aWt : List (BitVec 64),
            PrimalResColInnerInv P β j3.toNat nnz.toNat kt.toNat rWt aWt ∧
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m3b)
          (fun (kt, ()) => P.n - kt.toNat)
          (fun J3b hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨hk0Le, rW0, aW0, hCol0, hm0⟩)
          (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
        clear hm0; rcases hinv3b with ⟨hktLe, rWt, aWt, hColT, hm3b⟩
        have hrWtL := hColT.1; have haWtL := hColT.2.1; fguard => hktLt0 hktGe0
        · have hktLt : kt.toNat < P.n := hPn ▸ hktLt0
          obtain ⟨hkt1, hkt1Le, hktDec⟩ := bv64_measure_sub1 hktLt hPnLt64
          fsteps_straight
          refine wp_ld (ldF xjPtr kt.toNat (a8 _ kt) (fperm% hm3b) (hxjWsL.symm ▸ hktLt)) ?_
          fsteps_straight; rename_i hpk; revert r hpk; intro pk hpk
          refine wp_ld (ldF work2nPtr kt.toNat (a8 _ kt) (fperm% hm3b) (hrWtL.symm ▸ hktLt)) ?_
          fsteps_straight; rename_i hrk; revert r hrk; intro rk hrk
          refine stF work2nPtr kt.toNat rk (a8 _ kt) (fperm% hm3b) (hrWtL.symm ▸ hktLt)
            fun _ hmr => ?_; fsteps_straight
          refine wp_ld (ldF aPtr kt.toNat (a8 _ kt) (fperm% hmr) (haWtL.symm ▸ hktLt)) ?_
          fsteps_straight; rename_i hak; revert r hak; intro ak hak
          refine stF aPtr kt.toNat ak (a8 _ kt) (fperm% hmr) (haWtL.symm ▸ hktLt)
            fun _ hma => ?_; fsteps_straight
          rw [getElem_eq_getD rWt 0#64 (hrWtL.symm ▸ hktLt) rfl] at hrk
          rw [getElem_eq_getD aWt 0#64 (haWtL.symm ▸ hktLt) rfl] at hak
          have hStep1 := primalResColInnerInv_step1 hjLt3 hktLt hColT
            (hxjGet kt.toNat hktLt) hgbj hpk hrk hak
          exact ih3b (kt + 1#64, ()) _ hktDec ⟨hkt1Le, _, _, hkt1.symm ▸ hStep1, fperm% hma⟩
        · fsteps_straight
          have hktEq : kt.toNat = P.n := Nat.le_antisymm hktLe (hPn ▸ hktGe0)
          have hDone := primalResOuterInv_of_col_done hjLt3 hnnzLe3 (hktEq ▸ hColT)
          have hmBack : (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
              array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_l3) m3b := by
            rw [hSliceEq]; rw [hRinDef] at hm3b; exact fperm% hm3b
          exact hJcolOk (nnz + 1#64) rWt aWt m3b (hnnz1.symm ▸ hDone) hmBack
      clear hJtail0
      fguard => hn2560 _
      · have hn256 : 256 ≤ P.n := hPn ▸ hn2560
        fsplit_wp (pu_col_tier1_wp hPn hPnLt64 hn256 hjLt3 hxjWsL hxjGet hgbj
          (primalResColInnerInv_of_outer hOut3) hmIn0 hJtail)
      · fsteps_straight; apply wp_unroll_group; intro Jt2 hJt2
        have hJtail2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
            k.toNat ≤ P.n → PrimalResColInnerInv P β j3.toNat nnz.toNat k.toNat rW aW →
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
            Jt2 (k, ()) m' := fun k0 rW0 aW0 m0 hk0 hCol0 hm0 =>
          hJt2 (k0, ()) m0 <| by fsteps_straight; exact hJtail k0 rW0 aW0 m0 hk0 hCol0 hm0
        clear hJt2; fguard => hn1280 _
        · have hn128 : 128 ≤ P.n := hPn ▸ hn1280
          fsplit_wp (pu_col_tier2_wp hPn hPnLt64 hn128 hjLt3 hxjWsL hxjGet hgbj
            (primalResColInnerInv_of_outer hOut3) hmIn0 hJtail2)
        · fsplit_wp (pu_col_tier3_wp hPn hPnLt64 hjLt3 hxjWsL hxjGet hgbj
            (primalResColInnerInv_of_outer hOut3) hmIn0 hJtail2)
    · fsteps_straight
      have hbjF := hBetaFin ⟨j3.toNat, hjLt3⟩
      have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
      have hbj0 : β ⟨j3.toNat, hjLt3⟩ = 0 := by
        by_cases h0 : β ⟨j3.toNat, hjLt3⟩ = 0; · exact h0
        · exfalso; have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
          rw [hgb] at hbjEq0; exact Bool.false_ne_true (hbjEq0.symm.trans h1)
      exact hJcolOk nnz rWs3 aWs3 m3 (primalResOuterInv_step_zero hjLt3 hOut3 hbj0) hm3
  · fsteps_straight
    have hj3Eq : j3.toNat = P.p := Nat.le_antisymm hjLe3 (hPp ▸ hjGe30)
    have hOutFull : PrimalResOuterInv P β P.p nnz.toNat rWs3 aWs3 := hj3Eq ▸ hOut3
    have hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3 := by
      rw [hRl3Def] at hm3; dsimp only [PuMem, grpMem, pHdr, oHdr] at hm3 ⊢; exact fperm% hm3
    fsplit_wp (pu_fit_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm hVal0 hbetaL hBetaFin
      hBoxFeas hOutFull hm4 hRetFalse hRetTrue)

/-- `bwen_primal_upper` satisfies `bwenPrimalUpperSpec` with zero `sorry`. -/
public theorem bwen_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec) :
    ∀ xs m Q X, bwenPrimalUpperSpec xs m Q X →
      Func.wp Γ bwen_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, w2nWs, out0, R, hm, hVal, hbetaL, hw2nL, hQ⟩
  unfold Func.wp bwen_primal_upper_body
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, _, hyL, _, _, _, hloL, hhiL, _, _, hY, hC,
    _, _⟩
  let rWs0 : List (BitVec 64) := w2nWs.take P.n; let aWs0 : List (BitVec 64) := w2nWs.drop P.n
  have hnLeW2 : P.n ≤ w2nWs.length := hw2nL.symm ▸ Nat.le_mul_of_pos_left P.n (by decide : 0 < 2)
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le hnLeW2
  have haWs0L : aWs0.length = P.n := by
    dsimp only [aWs0]; rw [List.length_drop, hw2nL, Nat.two_mul, Nat.add_sub_cancel]
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws
  have hmUnf0 : PuMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb
      betaWs rWs0 aWs0 out0 R mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
    rw [array64_split_at work2nPtr w2nWs P.n hnLeW2,
      (addr_mul8 work2nPtr ps.n P.n hPn).symm] at hm
    dsimp only [PuMem, rWs0, aWs0]; exact fperm% hm
  clear hm
  let pHdr := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]
  let oHdr := array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode]
  have hmUnf0u := hmUnf0; dsimp only [PuMem] at hmUnf0u
  have hmProb : (pHdr ⋆ _) mem := fperm% hmUnf0u
  clear hmUnf0u
  have hLdN : loadVal mem i64 probPtr = some ps.n := by
    simpa [BitVec.add_zero] using
      loadVal_array64 (i := 0) (by dsimp only [List.length]; decide) hmProb
  have hLdP : loadVal mem i64 (probPtr + 8#64) = some ps.p :=
    loadVal_array64 (i := 1) (by dsimp only [List.length]; decide) hmProb
  have hLdLo : loadVal mem i64 (probPtr + 64#64) = some ps.pLo :=
    loadVal_array64 (i := 8) (by dsimp only [List.length]; decide) hmProb
  have hLdHi : loadVal mem i64 (probPtr + 72#64) = some ps.pHi :=
    loadVal_array64 (i := 9) (by dsimp only [List.length]; decide) hmProb
  fsteps_straight; refine wp_ld hLdN ?_; fsteps_straight; refine wp_ld hLdP ?_; fsteps_straight
  generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
  have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
    (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
  have hmUnf := hmUnf0; clear hmUnf0
  have hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m' := by
    intro rWs aWs outS errC m' hrL haL hm'
    refine hQ false (rWs ++ aWs) { outS with P_hi := ivPInfBits, errCode := errC } m'
      (by rw [List.length_append, hrL, haL, Nat.two_mul]) ?_ (fun h => nomatch h)
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
    dsimp only [PuMem] at hm'; rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
    exact fperm% hm'
  have hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas β ∧
        ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi) →
      Q (true, ()) m' := by
    intro rWs aWs outS pHi m' hrL haL hm' hres
    refine hQ true (rWs ++ aWs) { outS with P_hi := pHi } m'
      (by rw [List.length_append, hrL, haL, Nat.two_mul]) ?_ (fun _ => hres)
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
    dsimp only [PuMem] at hm'; rw [array64_append work2nPtr rWs aWs, hrL, haPtrEq]
    exact fperm% hm'
  refine wp_loop_inv_same (ts := [i64])
    (fun (j, ()) => j.toNat ≤ P.p ∧
      ∀ c : Fin P.p, c.val < j.toNat →
        f64IsFinite (betaWs.getD c.val 0#64) = true ∧ loSat (P.lo c) (β c) ∧ hiSat (P.hi c) (β c))
    (fun (j, ()) => P.p - j.toNat)
    (fun Jb hJb => by
      fsteps_straight; exact hJb _ ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun Jb (j, ()) hinvB ihB => ?_)
  rcases hinvB with ⟨hjLe, hfeas⟩; fguard => hjLt0 hjGe0
  · have hjLt : j.toNat < P.p := hPp ▸ hjLt0
    have hjBeta : j.toNat < betaWs.length := hbetaL.symm ▸ hjLt
    have hjLo : j.toNat < pb.loWs.length := hloL.symm ▸ hjLt
    have hjHi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
    have hmUnfU := hmUnf; dsimp only [PuMem] at hmUnfU
    fsteps_straight; refine wp_ld (ldF betaPtr j.toNat (a8 _ j) (fperm% hmUnfU) hjBeta) ?_
    fsteps_straight; apply wp_unroll_group; intro Jret hJret
    have hRetJ : Jret () mem := hJret () mem <| by
      fsteps_straight; refine wp_pu_st_out_err hmUnf rfl fun _ hm1 => ?_
      fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
      fsteps_straight; exact hRetFalse rWs0 aWs0 out0 2#64 _ hrWs0L haWs0L hm2
    clear hJret; fsteps_straight
    fguard => hbfF _; rotate_left 1; · fsteps_straight; exact hRetJ
    fsteps_straight; refine wp_ld hLdLo ?_; fsteps_straight
    refine wp_ld (ldF ps.pLo j.toNat (a8 _ j) (fperm% hmUnfU) hjLo) ?_
    fguard => hloLe _; rotate_left 1; · fsteps_straight; exact hRetJ
    fsteps_straight; refine wp_ld hLdHi ?_; fsteps_straight
    refine wp_ld (ldF ps.pHi j.toNat (a8 _ j) (fperm% hmUnfU) hjHi) ?_
    fguard => hhiLe _; rotate_left 1; · fsteps_straight; exact hRetJ
    clear hRetJ hmUnfU; fsteps_straight
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_max hjLt P.hp.2
    refine ihB (j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨hj1.symm ▸ hjLt, fun c hc => ?_⟩
    rw [hj1] at hc
    by_cases hcj : c.val = j.toNat
    · have hcEq : c = ⟨j.toNat, hjLt⟩ := Fin.ext hcj; subst hcEq
      have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
      have hglo := getElem_eq_getD pb.loWs 0#64 hjLo rfl
      have hghi := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
      have hbf : f64IsFinite (betaWs.getD j.toNat 0#64) = true :=
        hgb ▸ (f64IsFinite_iff_expMask _).mpr hbfF
      have hlo : loSat (P.lo ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) :=
        loSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.1 hbf (by rwa [← hglo, ← hgb])
      have hhi : hiSat (P.hi ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) :=
        hiSat_of_fcmp_le (hC ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.2 hbf (by rwa [← hghi, ← hgb])
      exact ⟨hbf, hlo, hhi⟩
    · exact hfeas c (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) hcj)
  · fsteps_straight
    have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGe0)
    have hBoxFeas : P.BoxFeas β := fun c => (hfeas c (hjEq.symm ▸ c.isLt)).2
    have hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true :=
      fun c => (hfeas c (hjEq.symm ▸ c.isLt)).1
    obtain ⟨R_l2, hRl2Def⟩ : ∃ R_l2 : Mem 64 → Prop,
        R_l2 = (array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          grpMem ⋆ array64 betaPtr betaWs ⋆ oHdr ⋆ R) := ⟨_, rfl⟩
    have hmL2 : (pHdr ⋆ array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs0 ⋆
        array64 aPtr aWs0 ⋆ R_l2) mem := by
      dsimp only [PuMem] at hmUnf; rw [hRl2Def]; dsimp only [grpMem, pHdr, oHdr]; exact fperm% hmUnf
    clear hmUnf hmProb hLdN hLdP hLdLo hLdHi
    refine wp_loop_inv_mu (ts := [i64])
      (fun (i, ()) ml => i.toNat ≤ P.n ∧ ∃ rWs aWs : List (BitVec 64),
        rWs.length = P.n ∧ aWs.length = P.n ∧
        (pHdr ⋆ array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l2) ml ∧
        ∀ k : Fin P.n, k.val < i.toNat →
          rWs.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
          aWs.getD k.val 0#64 = (pb.yWs.getD k.val 0#64) &&& ivAbsMask)
      (fun (i, ()) => P.n - i.toNat)
      (fun J2 hJ2 => by
        fsteps_straight; exact hJ2 _ _ ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L, hmL2,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun J2 (i, ()) ml hinv2 ih2 => ?_)
    clear hmL2; rcases hinv2 with ⟨hiLe, rWs, aWs, hrL, haL, hml, hinit⟩; fguard => hiLt0 hiGe0
    · have hiLt : i.toNat < P.n := hPn ▸ hiLt0
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_max hiLt P.hn.2
      fsteps_straight; have hmProbL : (pHdr ⋆ _) ml := fperm% hml
      have hLdY : loadVal ml i64 (probPtr + 32#64) = some ps.pY :=
        loadVal_array64 (i := 4) (by dsimp only [List.length]; decide) hmProbL
      refine wp_ld hLdY ?_; fsteps_straight
      refine wp_ld (ldF ps.pY i.toNat (a8 _ i) (fperm% hml) (hyL.symm ▸ hiLt)) ?_; fsteps_straight
      refine stF work2nPtr i.toNat (pb.yWs[i.toNat]'(hyL.symm ▸ hiLt)) (a8 _ i) (fperm% hml)
        (hrL.symm ▸ hiLt) fun _ hmr => ?_; fsteps_straight
      refine stF aPtr i.toNat ((pb.yWs[i.toNat]'(hyL.symm ▸ hiLt)) &&& ivAbsMask) (a8 _ i)
        (fperm% hmr) (haL.symm ▸ hiLt) fun _ hma => ?_; fsteps_straight
      refine ih2 (i + 1#64, ()) _ (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
        ⟨hi1.symm ▸ hiLt, _, _, by rw [List.length_set, hrL], by rw [List.length_set, haL],
         fperm% hma, fun k hk => ?_⟩
      rw [hi1] at hk
      by_cases hki : k.val = i.toNat
      · rw [hki, getD_set_self rWs i.toNat _ 0#64 (hrL.symm ▸ hiLt),
          getD_set_self aWs i.toNat _ 0#64 (haL.symm ▸ hiLt),
          getElem_eq_getD pb.yWs 0#64 (hyL.symm ▸ hiLt) rfl]
        exact ⟨rfl, rfl⟩
      · rw [getD_set_ne rWs i.toNat k.val _ 0#64 hki, getD_set_ne aWs i.toNat k.val _ 0#64 hki]
        exact hinit k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)
    · fsteps_straight
      have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGe0)
      have hInitAll : PrimalResOuterInv P β 0 0 rWs aWs :=
        primalResOuterInv_of_init hrL haL (fun k => (hY k).2)
          (fun k => hinit k (hiEq.symm ▸ k.isLt))
      have hmlP : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml := by
        rw [hRl2Def] at hml; dsimp only [PuMem, grpMem, pHdr, oHdr] at hml ⊢; exact fperm% hml
      fsplit_wp (pu_res_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm hVal0 hbetaL
        hBetaFin hBoxFeas hInitAll hmlP hRetFalse hRetTrue)

#assert_std3 primalResRowState_init
#assert_std3 primalResRowState_step
#assert_std3 primalResRowState_zero_eq
#assert_std3 primalResRowState_rump_upper
#assert_std3 primalResRowState_rump_lower
#assert_std3 primalResColInnerInv_step1
#assert_std3 primalResColInnerInv_step4
#assert_std3 bwen_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
