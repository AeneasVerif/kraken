/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.Tier2Elitist`: WP Proof for `bwen_vsolv_update_group_elitist` (`<= std3`)

Verifies memory safety and termination of `bwen_vsolv_update_group_elitist` against
`bwenVsolvUpdateGroupElitistSpec`, preserving `st` and all 9 untouched `VsolvBufs` fields while
mutating only `betaWs` and `rWs` across both flat depth-1 loops `j ∈ [g0, g1)`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Elitist

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Group-Index & Column-Address Helpers -/

private theorem gPtr_le_of_le (P : UnifiedProb)
    (a b : Fin ((if P.ng == 0 then 1 else P.ng) + 1)) (hab : a.val ≤ b.val) :
    P.gPtr a ≤ P.gPtr b := by
  have aux : ∀ d i : Nat, (hi : i + d < (if P.ng == 0 then 1 else P.ng) + 1) →
      P.gPtr ⟨i, by omega⟩ ≤ P.gPtr ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      exact Nat.le_trans (ih i (by omega))
        (Nat.le_of_lt (P.hgPtrMono ⟨i + d, by omega⟩))
  have hb := b.isLt
  have h := aux (b.val - a.val) a.val (by omega)
  have heq : (⟨a.val + (b.val - a.val), by omega⟩ :
      Fin ((if P.ng == 0 then 1 else P.ng) + 1)) = b :=
    Fin.ext (by dsimp only; omega)
  rwa [heq] at h

private theorem gPtr_bounds (P : UnifiedProb) (g : Nat) (hg : g < P.effNg) :
    P.g0 ⟨g, hg⟩ < P.g1 ⟨g, hg⟩ ∧ P.g1 ⟨g, hg⟩ ≤ P.p := by
  unfold UnifiedProb.g0 UnifiedProb.g1
  refine ⟨P.hgPtrMono ⟨g, hg⟩, ?_⟩
  have hle := gPtr_le_of_le P (⟨g, hg⟩ : Fin P.effNg).succ
    ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ (by
      unfold UnifiedProb.effNg at hg; dsimp only [Fin.succ]; omega)
  rwa [P.hgPtrLast] at hle

private theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  cases h : P.ng with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hne
  | succ _ => exact Nat.succ_pos _

private theorem valid_grp_g0 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → (0#64 : BitVec 64).toNat = P.g0 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩) := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g0
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by simp [hg0])
    rw [hfin, P.hgPtr0]; rfl
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc⟩

private theorem valid_grp_g1 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → ps.p.toNat = P.g1 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat + 1 < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩) := by
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g1
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg
      simp only [hP0, beq_self_eq_true, ↓reduceIte, Fin.val_succ, hg0]
    rw [hfin, P.hgPtrLast, hPp]
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    exact ⟨by omega,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).succ⟩

private theorem valid_grp_lens {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hne : ps.nGroups ≠ 0#64) :
    g.toNat < P.ng ∧ g.toNat < pb.gPtrWs.length ∧ g.toNat + 1 < pb.gPtrWs.length ∧
    g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
    (g + 1#64).toNat = g.toNat + 1 ∧
    (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩ ∧
    (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩ := by
  have hPpos := valid_ng_pos hVal hne
  have hlens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
  have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
  have hglt : g.toNat < P.ng := by
    unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
  have hpM := P.hp.2; have hngP := P.hng
  have hadd : (g + 1#64).toNat = g.toNat + 1 :=
    bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
  exact ⟨hglt, by omega, by omega, by omega, by omega, hadd,
    ((valid_grp_g0 hVal hg).2 hne).2, ((valid_grp_g1 hVal hg).2 hne).2⟩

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

private theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  rw [col_addr_eq hVal hj]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)] at hm
  refine ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by ac_rfl)⟩

/-! ## 2. Canonical Heap Invariant, Opaque Views & Call Framing Wrappers -/

private def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

private def BwenVsolvStateTail (stPtr : BitVec 64) (st : BwenVsolvStateStruct) : Mem 64 → Prop :=
  BwenCertOutMem stPtr st.cert ⋆
  cell64 (stPtr + 80#64) st.pTheta ⋆
  cell64 (stPtr + 88#64) st.pScreen ⋆
  cell64 (stPtr + 104#64) st.pColNormHi ⋆
  cell64 (stPtr + 112#64) st.pGrpFrob ⋆
  cell64 (stPtr + 128#64) st.pWork2n ⋆
  cell64 (stPtr + 136#64) st.pBetaPrev ⋆
  cell64 (stPtr + 144#64) st.pBetaTmp ⋆
  cell64 (stPtr + 152#64) st.pRTmp ⋆
  cell64 (stPtr + 160#64) st.iters

private theorem bwenVsolvStateMem_split_elitist (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st =
      (cell64 (stPtr + 72#64) st.pBeta ⋆
       cell64 (stPtr + 96#64) st.pColNorm2 ⋆
       cell64 (stPtr + 120#64) st.pR ⋆
       BwenVsolvStateTail stPtr st) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenVsolvStateTail BwenCertOutMem
  rw [array64_append, bwenCertOutStruct_toWords_length]
  have h12 : array64 (stPtr + BitVec.ofNat 64 (8 * 9))
      [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
       st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] =
      (cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 80#64) st.pTheta ⋆
       cell64 (stPtr + 88#64) st.pScreen ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
       cell64 (stPtr + 104#64) st.pColNormHi ⋆ cell64 (stPtr + 112#64) st.pGrpFrob ⋆
       cell64 (stPtr + 120#64) st.pR ⋆ cell64 (stPtr + 128#64) st.pWork2n ⋆
       cell64 (stPtr + 136#64) st.pBetaPrev ⋆ cell64 (stPtr + 144#64) st.pBetaTmp ⋆
       cell64 (stPtr + 152#64) st.pRTmp ⋆ cell64 (stPtr + 160#64) st.iters) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; ac_rfl
  rw [h12]; ac_rfl

/-- Heap invariant parameterized only by the two mutated buffers (`betaWs`, `rWs`). -/
private def ElitistMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (betaWs rWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs := rWs } ⋆ R

private def ElitistInv (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop)
    (ml : Mem 64) : Prop :=
  ∃ betaWs rWs : List (BitVec 64),
    betaWs.length = P.p ∧ rWs.length = P.n ∧
    ElitistMem probPtr stPtr ps pb st sb betaWs rWs R ml

private def ElitistUntouched (stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (rWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  BwenVsolvStateTail stPtr st ⋆
  array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
  array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
  array64 st.pR rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
  array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
  array64 st.pRTmp sb.rTmpWs ⋆ R

private theorem elitist_view_hdr {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs := rWs } ⋆ R)) m := by
  unfold ElitistMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem elitist_view_grp_pos {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m) (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs := rWs } ⋆ R)) m := by
  unfold ElitistMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  simp only [hne, ↓reduceIte] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem elitist_view_beta {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m) :
    (cell64 (stPtr + 72#64) st.pBeta ⋆ array64 st.pBeta betaWs ⋆
      OpaqueFrame (ProbMem probPtr ps pb ⋆
        cell64 (stPtr + 96#64) st.pColNorm2 ⋆ cell64 (stPtr + 120#64) st.pR ⋆
        BwenVsolvStateTail stPtr st ⋆
        array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
        array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
        array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR rWs ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold ElitistMem VsolvStateMem at hm
  rw [bwenVsolvStateMem_split_elitist] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem elitist_view_loop2 {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
      cell64 (stPtr + 120#64) st.pR ⋆
      array64 st.pBeta betaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      OpaqueFrame (ElitistUntouched stPtr ps pb st sb rWs R)) m := by
  unfold ElitistMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem at hm
  rw [bwenVsolvStateMem_split_elitist] at hm
  unfold OpaqueFrame ElitistUntouched; exact sep_cast hm (by ac_rfl)

private theorem elitist_of_loop2 {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs' rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
      cell64 (stPtr + 120#64) st.pR ⋆
      array64 st.pBeta betaWs' ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      OpaqueFrame (ElitistUntouched stPtr ps pb st sb rWs R)) m) :
    ElitistMem probPtr stPtr ps pb st sb betaWs' rWs R m := by
  unfold OpaqueFrame ElitistUntouched at hm
  unfold ElitistMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem
  rw [bwenVsolvStateMem_split_elitist]
  exact sep_cast hm (by ac_rfl)

private theorem dot_elitist_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, st.pR, ps.n, ()))
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call "bwen_vsolv_dot" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit hVal hj
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, rWs,
    ElitistMem probPtr stPtr ps pb st sb betaWs rWs R, hm, ?_, ?_, ?_, ?_, fun r _ _ => hk r⟩
  · intro mR hmR
    refine ⟨probMem_col_slice (R := VsolvStateMem stPtr st { sb with betaWs, rWs } ⋆ R)
        (by unfold ElitistMem at hmR; exact sep_cast hmR (by ac_rfl)) hVal hj, ?_⟩
    unfold ElitistMem VsolvStateMem at hmR
    exact ⟨ProbMem probPtr ps pb ⋆ BwenVsolvStateMem stPtr st ⋆
      array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
      array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
      array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
      array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R,
      sep_cast hmR (by ac_rfl)⟩
  · simp [List.length_take, List.length_drop, hPn]; omega
  · omega
  · unfold bwenMaxDim at hnM; omega

private theorem axpy_elitist_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {probPtr stPtr j scale : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, i64]}
    {k : Tup Val [] → Expr Val Cont rs}
    (hargs : vals args = (st.pR, ps.pX + j * ps.n * 8#64, scale, ps.n, ()))
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ (rWs' : List (BitVec 64)) (m' : Mem 64),
      rWs'.length = P.n → ElitistMem probPtr stPtr ps pb st sb betaWs rWs' R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call "bwen_vsolv_axpy" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit hVal hj
  let Rrest : Mem 64 → Prop :=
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
    array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R
  have hmAx : (array64 st.pR rWs ⋆
      array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Rrest) m := by
    rw [col_addr_eq hVal hj]
    unfold ElitistMem ProbMem VsolvStateMem at hm
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
    dsimp only [Rrest]; exact sep_cast hm (by ac_rfl)
  refine head_wp_call hargs ?_
  refine hAxpy _ m _ X ⟨rWs, (pb.xWs.drop (j.toNat * P.n)).take P.n, Rrest, hmAx,
    by omega, by simp [List.length_take, List.length_drop, hPn]; omega,
    by unfold bwenMaxDim at hnM; omega, fun rWs' m' hrL' hm' _ => ?_⟩
  have hmRe : ElitistMem probPtr stPtr ps pb st sb betaWs rWs' R m' := by
    rw [col_addr_eq hVal hj] at hm'
    unfold ElitistMem ProbMem VsolvStateMem
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit]
    dsimp only [Rrest] at hm'; exact sep_cast hm' (by ac_rfl)
  exact hk rWs' m' (by omega) hmRe

/-! ## 3. Inline Group-Accessor Join Lemmas -/

private theorem wp_bwen_grp_start {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g0 : BitVec 64), g0.toNat = P.g0 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g0, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g0, ()) => g0.toNat = P.g0 ⟨g.toNat, hg⟩)
    (fun J (g0, ()) h => hk J g0 h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := elitist_view_hdr hm
    sym => fsteps; tactic => exact (valid_grp_g0 hVal hg).1 hng0
  · obtain ⟨_, h1, _, _, _, _, hEq, _⟩ := valid_grp_lens hVal hg hng0
    have hmP := elitist_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
        exact hEq

private theorem wp_bwen_grp_end {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g1 : BitVec 64), g1.toNat = P.g1 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g1, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 8, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.add i64) (Arg.var g, Arg.imm 1, ())) fun p =>
           .let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g1, ()) => g1.toNat = P.g1 ⟨g.toNat, hg⟩)
    (fun J (g1, ()) h => hk J g1 h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := elitist_view_hdr hm
    sym => fsteps; tactic => exact (valid_grp_g1 hVal hg).1 hng0
  · obtain ⟨_, _, h2, _, _, hadd, _, hEq⟩ := valid_grp_lens hVal hg hng0
    have hmP := elitist_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
        exact hEq

private theorem wp_bwen_grp_kind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont rs}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i32]) (kd : BitVec 32), wp Γ Q X (k (J, ()) (kd, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 88, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ())))) m := by
  refine wp_join_same_uncond (fun J (kd, ()) => hk J kd) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := elitist_view_hdr hm; sym => fsteps
  · obtain ⟨_, _, _, h3, _, _, _, _⟩ := valid_grp_lens hVal hg hng0
    have hmP := elitist_view_grp_pos hm hng0; sym => fsteps

private theorem wp_bwen_grp_weight {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [f64]) (gw : BitVec 64), wp Γ Q X (k (J, ()) (gw, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[f64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 96, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 8, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load f64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ())))) m := by
  refine wp_join_same_uncond (fun J (gw, ()) => hk J gw) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := elitist_view_hdr hm; sym => fsteps
  · obtain ⟨_, _, _, _, h4, _, _, _⟩ := valid_grp_lens hVal hg hng0
    have hmP := elitist_view_grp_pos hm hng0; sym => fsteps

/-! ## 4. FrameCalc WP Proof for `bwen_vsolv_update_group_elitist` -/

private c0_subexpr! loop2Sub from bwen_vsolv_update_group_elitist_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private theorem elitist_loop2_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g0 g1 effGw sG : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hVal : ValidatedProb ps pb P)
    (hbL : sb.betaWs.length = P.p) (hrL : sb.rWs.length = P.n)
    (hcn2L : sb.cn2Ws.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hm0 : ElitistMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs R mem)
    (hQelit : ∀ (md : BitVec 64) (betaWs' rWs' : List (BitVec 64)) (ml : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n →
      ElitistMem probPtr stPtr ps pb st sb betaWs' rWs' R ml → Q (md, ()) ml) :
    wp Γ Q X (loop2Sub probPtr stPtr ps.n g0 g1 effGw sG) mem := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold loop2Sub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [f64, i64, f64])
        (fun (_, j, _, ()) ml => j.toNat ≤ g1.toNat ∧
          ElitistInv probPtr stPtr ps pb P st sb R ml)
        (fun (_, j, _, ()) _ => g1.toNat - j.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (sG2, j, maxDiff, ()) ml hinv2 ih2 => ?_)
      · sym => fsteps; tactic => exact ⟨hg01, sb.betaWs, sb.rWs, hbL, hrL, hm0⟩
      · rcases hinv2 with ⟨hjLe, betaWsL, rWsL, hbLL, hrLL, hmL⟩
        have hL2 := elitist_view_loop2 hmL
        clear hm0
        sym =>
          fsteps_nogrp
          · -- Loop 2 body (`j < g1`)
            fjoin_same
            · -- After `s_other`, before `bwen_vsolv_dot`
              fsteps_nogrp
              ftactic =>
                have hjLt : j.toNat < g1.toNat := by assumption
                have hjp : j.toNat < P.p := by omega
                refine dot_elitist_wp hDot rfl hmL hVal hjp hrLL fun dotVal => ?_
                sym =>
                  fsteps_nogrp
                  fjoin_same
                  · -- After `bwen_vsolv_scalar_prox_step`: `if (diff != 0.0)`
                    fsteps_nogrp
                    fjoin! (fun (_ : Tup Val [f64, f64]) ml' =>
                      ElitistInv probPtr stPtr ps pb P st sb R ml')
                    · -- After `if (diff != 0.0)`: `j = j + 1ULL`
                      fsteps
                      · tactic =>
                          have h1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                          rw [h1]; omega
                      · tactic =>
                          have h1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                          exact ⟨by rw [h1]; omega, by assumption⟩
                    · -- Entry of `if (diff != 0.0)`
                      fsteps_nogrp
                      · -- `diff != 0.0`: store `beta[j]`, call `axpy`
                        ftactic =>
                          rename_i pk _ hpk hm1
                          have hm1E : ElitistMem probPtr stPtr ps pb st sb pk rWsL R _ :=
                            elitist_of_loop2 (sep_cast hm1 (by ac_rfl))
                          refine axpy_elitist_wp hAxpy rfl hm1E hVal hjp hrLL
                            fun rWs' m2 hrL' hm2 => ?_
                          sym =>
                            fsteps_nogrp
                            fjoin_same
                            · fsteps_nogrp
                              fjoin_same
                              · fsteps
                                tactic =>
                                  exact ⟨pk, rWs', by omega, hrL', hm2⟩
                              · fsteps
                            · fsteps
                      · -- `diff == 0.0`
                        tactic => exact ⟨betaWsL, rWsL, hbLL, hrLL, hmL⟩
                  · -- Inside `bwen_vsolv_scalar_prox_step` (100% pure!)
                    ftactic =>
                      clear hL2 hmL
                      sym =>
                        fsteps_nogrp
                        · -- `!(a_j > 0.0)`: `iv_clamp(0.0, lo, hi)`
                          fjoin_same
                          · fsteps
                          · fsteps_nogrp
                            fjoin_same
                            · fsteps
                        · -- `a_j > 0.0`: `x_unc` then `iv_clamp(x_unc, lo, hi)`
                          fjoin_same
                          · fsteps_nogrp
                            fjoin_same
                            · fsteps
                            · fsteps_nogrp
            · -- Entry of `if (eff_gw > 0.0)` for `s_other`
              ftactic =>
                clear hL2 hmL
                sym =>
                  fsteps_nogrp
                  fjoin_same
                  · fsteps
          · -- Loop 2 exit (`!(j < g1)`)
            tactic => exact hQelit maxDiff betaWsL rWsL ml hbLL hrLL hmL

/-- `bwen_vsolv_update_group_elitist` satisfies `bwenVsolvUpdateGroupElitistSpec`. -/
public theorem bwen_vsolv_update_group_elitist_wp (Γ : Env)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec) :
    ∀ xs m Q X, bwenVsolvUpdateGroupElitistSpec xs m Q X →
      Func.wp Γ bwen_vsolv_update_group_elitist_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  unfold Func.wp bwen_vsolv_update_group_elitist_body
  dsimp only
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hgBd := gPtr_bounds P g.toNat hg
  have hQelit : ∀ (md : BitVec 64) (betaWs' rWs' : List (BitVec 64)) (ml : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n →
      ElitistMem probPtr stPtr ps pb st sb betaWs' rWs' R ml → Q (md, ()) ml := by
    intro md betaWs' rWs' ml hbL' hrL' hml
    exact hQ md { sb with betaWs := betaWs', rWs := rWs' } ml
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨hbL', hthL, hscL, hcn2L, hcnhL, hgfL, hrL', hw2nL, hbpL, hbtL, hrtL⟩ hml
  have hm0 : ElitistMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs R mem := hm
  have hHdr0 := elitist_view_hdr hm0
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_bwen_grp_start hm0 hVal hg fun _ g0 hg0 => ?_
      refine wp_bwen_grp_end hm0 hVal hg fun _ g1 hg1 => ?_
      refine wp_bwen_grp_kind hm0 hVal hg fun _ kd => ?_
      have hg01 : g0.toNat ≤ g1.toNat := by omega
      have hg1p : g1.toNat ≤ P.p := by omega
      sym =>
        fsteps_nogrp
        fjoin_same
        · -- After `eff_gw`: `if (eff_gw > 0.0) { while (j < g1) ... }`
          fsteps_nogrp
          fjoin_same
          · -- After Loop 1: Loop 2 `while (j < g1)`
            ftactic =>
              dsimp only
              fsplit_wp (elitist_loop2_wp hDot hAxpy hVal hbL hrL hcn2L hg01 hg1p hm0 hQelit)
          · -- Entry of `if (eff_gw > 0.0)` for Loop 1
            fsteps_nogrp
            ftactic =>
              have hBeta := elitist_view_beta hm0
              clear hHdr0
              refine wp_loop_inv_same (ts := [f64, i64])
                (fun (_, j, ()) => j.toNat ≤ g1.toNat)
                (fun (_, j, ()) => g1.toNat - j.toNat)
                (fun J1 hJ1 => ?_) (fun J1 (sG1, j, ()) hinv1 ih1 => ?_)
              · sym => fsteps; tactic => exact hg01
              · sym =>
                  fsteps
                  · tactic =>
                      have h1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                      rw [h1]; omega
                  · tactic =>
                      have h1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                      rw [h1]; omega
        · -- Entry of `(kd == BWEN_KIND_BWEN) ? 0.0 : bwen_grp_weight(prob, g)`
          fsteps_nogrp
          ftactic =>
            refine wp_bwen_grp_weight hm0 hVal hg fun _ gw => ?_
            sym => fsteps

#assert_std3 bwen_vsolv_update_group_elitist_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Elitist
