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
# `NumOpt.Proofs.Solver.Tier2Sgl`: WP Proofs for SGL Bisection & Group Update (`<= std3`)

Verifies memory safety and termination (`<= std3`) of:
1. `bwen_vsolv_sgl_bisect_t` against `bwenVsolvSglBisectTSpec` (2 nested read-only loops:
   `bi < 52u` with early break and `j ∈ [g0, g1)`, zero heap mutations).
2. `bwen_vsolv_update_group_sgl` against `bwenVsolvUpdateGroupSglSpec` (`gw == 0` and
   `g1 - g0 == 1` fast paths plus 2 flat depth-1 loops `j ∈ [g0, g1)`, preserving `st` and all 8
   untouched `VsolvBufs` fields while mutating only `betaWs`, `rWs`, and `betaTmpWs`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Sgl

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Group-Index, Column-Address & Offset Helpers -/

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

private theorem betaTmp_addr_eq (base g0 : BitVec 64) {p : Nat}
    (hg0 : g0.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    base + g0 * 8#64 = base + BitVec.ofNat 64 (8 * g0.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  unfold bwenMaxDim at hpM
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mul_comm 8]

private theorem bv64_step_le {j g1 : BitVec 64} {p : Nat}
    (hj : j.toNat < g1.toNat) (hg1 : g1.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    (j + 1).toNat = j.toNat + 1 ∧
    g1.toNat - (j + 1).toNat < g1.toNat - j.toNat ∧
    (j + 1).toNat ≤ g1.toNat := by
  have h1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
  refine ⟨h1, ?_, ?_⟩ <;> (rw [h1]; omega)

private theorem take_append_pk_len {xs pk : List (BitVec 64)} {g0 p : Nat}
    (hxs : xs.length = p) (hg0 : g0 ≤ p) (hpk : pk.length = (xs.drop g0).length) :
    (xs.take g0 ++ pk).length = p := by
  rw [List.length_append, List.length_take_of_le (by omega), hpk, List.length_drop, hxs]; omega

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

private def BwenVsolvStateTailSgl (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    Mem 64 → Prop :=
  BwenCertOutMem stPtr st.cert ⋆
  cell64 (stPtr + 80#64) st.pTheta ⋆
  cell64 (stPtr + 88#64) st.pScreen ⋆
  cell64 (stPtr + 104#64) st.pColNormHi ⋆
  cell64 (stPtr + 128#64) st.pWork2n ⋆
  cell64 (stPtr + 136#64) st.pBetaPrev ⋆
  cell64 (stPtr + 152#64) st.pRTmp ⋆
  cell64 (stPtr + 160#64) st.iters

private theorem bwenVsolvStateMem_split_sgl (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st =
      (cell64 (stPtr + 72#64) st.pBeta ⋆
       cell64 (stPtr + 96#64) st.pColNorm2 ⋆
       cell64 (stPtr + 112#64) st.pGrpFrob ⋆
       cell64 (stPtr + 120#64) st.pR ⋆
       cell64 (stPtr + 144#64) st.pBetaTmp ⋆
       BwenVsolvStateTailSgl stPtr st) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenVsolvStateTailSgl BwenCertOutMem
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

/-- Heap invariant parameterized only by the 3 mutated buffers (`betaWs`, `rWs`, `betaTmpWs`). -/
private def SglMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (betaWs rWs betaTmpWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆
  VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs := rWs, betaTmpWs := betaTmpWs } ⋆ R

private def SglInv (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop)
    (ml : Mem 64) : Prop :=
  ∃ betaWs rWs betaTmpWs : List (BitVec 64),
    betaWs.length = P.p ∧ rWs.length = P.n ∧ betaTmpWs.length = P.p ∧
    SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R ml

private def SglGradTail (stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (rWs betaTmpPre : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  BwenVsolvStateTailSgl stPtr st ⋆
  array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
  array64 st.pColNormHi sb.cnhWs ⋆
  array64 st.pR rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
  array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp betaTmpPre ⋆
  array64 st.pRTmp sb.rTmpWs ⋆ R

private theorem sgl_view_hdr {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        VsolvStateMem stPtr st
          { sb with betaWs := betaWs, rWs := rWs, betaTmpWs := betaTmpWs } ⋆ R)) m := by
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem sgl_view_grp_pos {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m) (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      OpaqueFrame (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        VsolvStateMem stPtr st
          { sb with betaWs := betaWs, rWs := rWs, betaTmpWs := betaTmpWs } ⋆ R)) m := by
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  simp only [hne, ↓reduceIte] at hm
  unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem sgl_view_grad (g0 : BitVec 64) {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs rWs betaTmpWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {p : Nat}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hbtL : betaTmpWs.length = p) (hg0 : g0.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
      cell64 (stPtr + 112#64) st.pGrpFrob ⋆ cell64 (stPtr + 120#64) st.pR ⋆
      cell64 (stPtr + 144#64) st.pBetaTmp ⋆
      array64 st.pBeta betaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      array64 st.pGrpFrob sb.gfrobWs ⋆
      array64 (st.pBetaTmp + g0 * 8#64) (betaTmpWs.drop g0.toNat) ⋆
      OpaqueFrame (SglGradTail stPtr ps pb st sb rWs (betaTmpWs.take g0.toNat) R)) m := by
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem at hm
  rw [bwenVsolvStateMem_split_sgl] at hm
  rw [array64_split_at st.pBetaTmp betaTmpWs g0.toNat (by omega)] at hm
  rw [betaTmp_addr_eq st.pBetaTmp g0 hg0 hpM]
  unfold OpaqueFrame SglGradTail; exact sep_cast hm (by ac_rfl)

private theorem sgl_of_grad (g0 : BitVec 64) {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs' rWs betaTmpPre betaTmpPost : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {p : Nat}
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
      cell64 (stPtr + 112#64) st.pGrpFrob ⋆ cell64 (stPtr + 120#64) st.pR ⋆
      cell64 (stPtr + 144#64) st.pBetaTmp ⋆
      array64 st.pBeta betaWs' ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      array64 st.pGrpFrob sb.gfrobWs ⋆
      array64 (st.pBetaTmp + g0 * 8#64) betaTmpPost ⋆
      OpaqueFrame (SglGradTail stPtr ps pb st sb rWs betaTmpPre R)) m)
    (hpreL : betaTmpPre.length = g0.toNat) (hg0 : g0.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    SglMem probPtr stPtr ps pb st sb betaWs' rWs (betaTmpPre ++ betaTmpPost) R m := by
  unfold OpaqueFrame SglGradTail at hm
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem
  rw [bwenVsolvStateMem_split_sgl, array64_append, hpreL, ← betaTmp_addr_eq st.pBetaTmp g0 hg0 hpM]
  exact sep_cast hm (by ac_rfl)

private theorem dot_sgl_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, st.pR, ps.n, ()))
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call "bwen_vsolv_dot" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit hVal hj
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, rWs,
    SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R, hm, ?_, ?_, ?_, ?_, fun r _ _ => hk r⟩
  · intro mR hmR
    refine ⟨probMem_col_slice
        (R := VsolvStateMem stPtr st { sb with betaWs, rWs, betaTmpWs } ⋆ R)
        (by unfold SglMem at hmR; exact sep_cast hmR (by ac_rfl)) hVal hj, ?_⟩
    unfold SglMem VsolvStateMem at hmR
    exact ⟨ProbMem probPtr ps pb ⋆ BwenVsolvStateMem stPtr st ⋆
      array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
      array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
      array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
      array64 st.pBetaTmp betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R,
      sep_cast hmR (by ac_rfl)⟩
  · simp [List.length_take, List.length_drop, hPn]; omega
  · omega
  · unfold bwenMaxDim at hnM; omega

private theorem axpy_sgl_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {probPtr stPtr j scale : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, i64]}
    {k : Tup Val [] → Expr Val Cont rs}
    (hargs : vals args = (st.pR, ps.pX + j * ps.n * 8#64, scale, ps.n, ()))
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ (rWs' : List (BitVec 64)) (m' : Mem 64),
      rWs'.length = P.n → SglMem probPtr stPtr ps pb st sb betaWs rWs' betaTmpWs R m' →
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
    array64 st.pBetaTmp betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R
  have hmAx : (array64 st.pR rWs ⋆
      array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Rrest) m := by
    rw [col_addr_eq hVal hj]
    unfold SglMem ProbMem VsolvStateMem at hm
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
    dsimp only [Rrest]; exact sep_cast hm (by ac_rfl)
  refine head_wp_call hargs ?_
  refine hAxpy _ m _ X ⟨rWs, (pb.xWs.drop (j.toNat * P.n)).take P.n, Rrest, hmAx,
    by omega, by simp [List.length_take, List.length_drop, hPn]; omega,
    by unfold bwenMaxDim at hnM; omega, fun rWs' m' hrL' hm' _ => ?_⟩
  have hmRe : SglMem probPtr stPtr ps pb st sb betaWs rWs' betaTmpWs R m' := by
    rw [col_addr_eq hVal hj] at hm'
    unfold SglMem ProbMem VsolvStateMem
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit]
    dsimp only [Rrest] at hm'; exact sep_cast hm' (by ac_rfl)
  exact hk rWs' m' (by omega) hmRe

private theorem bisect_sgl_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBisect : Γ.Has "bwen_vsolv_sgl_bisect_t" bwenVsolvSglBisectTSpec)
    {probPtr stPtr g lg tHi : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, f64, f64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, stPtr, g, lg, tHi, ()))
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (hVal : ValidatedProb ps pb P)
    (hWf : VsolvBufsWf P.n P.p P.ng st { sb with betaWs, rWs, betaTmpWs })
    (hg : g.toNat < P.effNg)
    (hk : ∀ tStar : BitVec 64, wp Γ Q X (k (tStar, ())) m) :
    wp Γ Q X (Expr.call "bwen_vsolv_sgl_bisect_t" args k) m := by
  refine head_wp_call hargs ?_
  exact hBisect _ m _ X ⟨ps, pb, P, st, { sb with betaWs, rWs, betaTmpWs }, R,
    hm, hVal, hWf, hg, fun tStar => hk tStar⟩

/-! ## 3. Inline Group-Accessor Join Lemmas -/

private theorem wp_bwen_grp_start {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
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
  · have hH := sgl_view_hdr hm
    sym => fsteps; tactic => exact (valid_grp_g0 hVal hg).1 hng0
  · obtain ⟨_, h1, _, _, _, _, hEq, _⟩ := valid_grp_lens hVal hg hng0
    have hmP := sgl_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
        exact hEq

private theorem wp_bwen_grp_end {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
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
  · have hH := sgl_view_hdr hm
    sym => fsteps; tactic => exact (valid_grp_g1 hVal hg).1 hng0
  · obtain ⟨_, _, h2, _, _, hadd, _, hEq⟩ := valid_grp_lens hVal hg hng0
    have hmP := sgl_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
        exact hEq

private theorem wp_bwen_grp_weight {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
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
  · have hH := sgl_view_hdr hm; sym => fsteps
  · obtain ⟨_, _, _, _, h4, _, _, _⟩ := valid_grp_lens hVal hg hng0
    have hmP := sgl_view_grp_pos hm hng0; sym => fsteps

/-! ## 4. FrameCalc WP Proof for `bwen_vsolv_sgl_bisect_t` -/

/-- `bwen_vsolv_sgl_bisect_t` satisfies `bwenVsolvSglBisectTSpec` (read-only & terminating). -/
public theorem bwen_vsolv_sgl_bisect_t_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvSglBisectTSpec xs m Q X →
      Func.wp Γ bwen_vsolv_sgl_bisect_t_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, lg, tHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  unfold Func.wp bwen_vsolv_sgl_bisect_t_body
  dsimp only
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hWf with ⟨hbL, _, _, _, _, _, _, _, _, hbtL, _⟩
  have hgBd := gPtr_bounds P g.toNat hg
  have hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem := hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_bwen_grp_start hm0 hVal hg fun _ g0 hg0 => ?_
      refine wp_bwen_grp_end hm0 hVal hg fun _ g1 hg1 => ?_
      refine wp_bwen_grp_weight hm0 hVal hg fun _ gw => ?_
      have hg01 : g0.toNat < g1.toNat := by omega
      have hg1p : g1.toNat ≤ P.p := by omega
      have hG0 := sgl_view_grad g0 hm0 hbtL (by omega) hpM
      have hdropL : (sb.betaTmpWs.drop g0.toNat).length = P.p - g0.toNat := by
        simp [List.length_drop, hbtL]
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_while_break_state
            (brkTs := [f64, f64, i32]) (lpTs := [f64, f64, i32])
            (fun x => x) (fun _ mlB => mlB = mem)
            (fun x => x) (fun (_, _, bi, ()) => 52 - bi.toNat)
            (fun (_, _, bi, ()) mlL => mlL = mem ∧ bi.toNat ≤ 52)
            (fun B bst mlB hB => ?_)
            (fun B L (loT, hiT, bi, ()) mlL hB ihL hinvL => ?_)
            (fun B L hB hL => ?_)
          · -- Break block: `return 0.5 * (lo_t + hi_t)`
            subst hB
            sym => fsteps
          · -- Outer loop body: `while (bi < 52u)`
            rcases hinvL with ⟨rfl, hbiLe⟩
            sym =>
              fsteps_nogrp
              · -- `tm <= lo_t` -> break
                tactic => exact rfl
              · -- `tm >= hi_t` -> break
                tactic => exact rfl
              · -- Inner loop `while (j < g1)` (read-only!)
                ftactic =>
                  have hbiLt : bi.toNat < 52 := by assumption
                  refine wp_loop_inv_same (ts := [f64, i64])
                    (fun (_, j, ()) => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat)
                    (fun (_, j, ()) => g1.toNat - j.toNat)
                    (fun J2 hJ2 => ?_) (fun J2 (x2, j, ()) hinv2 ih2 => ?_)
                  · sym => fsteps; tactic => exact ⟨Nat.le_refl _, by omega⟩
                  · rcases hinv2 with ⟨hg0j, hjg1⟩
                    have hsub : (j - g0).toNat = j.toNat - g0.toNat := by bv_omega
                    sym =>
                      fsteps_nogrp
                      · -- Inner loop body (`j < g1`)
                        fjoin_same
                        · -- After `bwen_vsolv_scalar_prox_step`
                          fsteps
                          · tactic =>
                              have h1 := bv64_add1_toNat j
                                (by unfold bwenMaxDim at hpM; omega)
                              rw [h1]; omega
                          · tactic =>
                              have h1 := bv64_add1_toNat j
                                (by unfold bwenMaxDim at hpM; omega)
                              exact ⟨by rw [h1]; omega, by rw [h1]; omega⟩
                        · -- Inside `bwen_vsolv_scalar_prox_step` (100% pure!)
                          ftactic =>
                            clear hG0 hm0
                            sym =>
                              fsteps_nogrp
                              · fjoin_same
                                · fsteps
                                · fsteps_nogrp
                                  fjoin_same
                                  · fsteps
                              · fjoin_same
                                · fsteps_nogrp
                                  fjoin_same
                                  · fsteps
                                  · fsteps_nogrp
                      · -- Inner loop exit (`!(j < g1)`): update `lo_t`/`hi_t`, `bi++`
                        fsteps_nogrp
                        fjoin_same
                        · fsteps
                          · tactic => bv_omega
                          · tactic => exact ⟨rfl, by bv_omega⟩
                        · fsteps
              · -- `!(tm > 0.0)` -> break
                tactic => exact rfl
              · -- `!(bi < 52u)` -> break
                tactic => exact rfl
          · -- Outer loop entry
            sym => fsteps; tactic => exact ⟨rfl, by decide⟩

/-! ## 5. FrameCalc WP Proof for `bwen_vsolv_update_group_sgl` -/

private c0_subexpr! sglMainSub from bwen_vsolv_update_group_sgl_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! sglLoop2Sub from sglMainSub at
  [to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0]

private theorem sgl_loop2_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g0 g1 gw lg scale tStar : BitVec 64} {unif : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {btL : List (BitVec 64)} {ml : Mem 64}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hVal : ValidatedProb ps pb P)
    (hbL : sb.betaWs.length = P.p) (hrL : sb.rWs.length = P.n)
    (hbtLL : btL.length = P.p)
    (hg01 : g0.toNat < g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hmL : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R ml)
    (hQsgl : ∀ (md : BitVec 64) (betaWs' rWs' betaTmpWs' : List (BitVec 64)) (m' : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n → betaTmpWs'.length = P.p →
      SglMem probPtr stPtr ps pb st sb betaWs' rWs' betaTmpWs' R m' → Q (md, ()) m') :
    wp Γ Q X (sglLoop2Sub probPtr stPtr ps.n g0 g1 gw lg
      (st.pBetaTmp + g0 * 8#64) unif scale tStar) ml := by
  unfold sglLoop2Sub
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hg0Le : g0.toNat ≤ P.p := Nat.le_of_lt (Nat.lt_of_lt_of_le hg01 hg1p)
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, f64])
        (fun (j2, _, ()) ml2 =>
          g0.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1.toNat ∧
          ∃ b2 r2 : List (BitVec 64),
            b2.length = P.p ∧ r2.length = P.n ∧
            SglMem probPtr stPtr ps pb st sb b2 r2 btL R ml2)
        (fun (j2, _, ()) _ => g1.toNat - j2.toNat)
        (fun J2 hJ2 => ?_)
        (fun J2 (j2, maxDiff, ()) ml2 hinv2 ih2 => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨Nat.le_refl _, Nat.le_of_lt hg01, sb.betaWs, sb.rWs, hbL, hrL, hmL⟩
      · rcases hinv2 with ⟨hg0j2, hj2g1, b2, r2, hb2L, hr2L, hm2⟩
        have hG2 := sgl_view_grad g0 hm2 hbtLL hg0Le hpM
        have hdrop2L : (btL.drop g0.toNat).length = P.p - g0.toNat := by
          simp [List.length_drop, hbtLL]
        have hsub2 : (j2 - g0).toNat = j2.toNat - g0.toNat := BitVec.toNat_sub_of_le hg0j2
        clear hmL
        sym =>
          fsteps_nogrp
          · -- Loop 2 body (`j2 < g1`)
            fjoin_same
            · -- After computing `nb`: `if (diff != 0.0)`
              fsteps_nogrp
              fjoin! (fun (_ : Tup Val [f64]) ml3 =>
                ∃ b3 r3 : List (BitVec 64),
                  b3.length = P.p ∧ r3.length = P.n ∧
                  SglMem probPtr stPtr ps pb st sb b3 r3 btL R ml3)
              · -- After `if (diff != 0.0)`: `j2 = j2 + 1ULL`
                fsteps
                · tactic =>
                    have hj2Lt : j2.toNat < g1.toNat := by assumption
                    exact (bv64_step_le hj2Lt hg1p hpM).2.1
                · tactic =>
                    rename_i b3 r3 hb3 hr3 hm3
                    have hj2Lt : j2.toNat < g1.toNat := by assumption
                    have hst := bv64_step_le hj2Lt hg1p hpM
                    exact ⟨hst.1 ▸ Nat.le_trans hg0j2 (Nat.le_succ _),
                      hst.2.2, b3, r3, hb3, hr3, hm3⟩
              · -- Entry of `if (diff != 0.0)`
                fsteps_nogrp
                · -- `diff != 0.0`: store `st->beta[j2]`, call `axpy`
                  ftactic =>
                    have hj2Lt : j2.toNat < g1.toNat := by assumption
                    have hj2p : j2.toNat < P.p := Nat.lt_of_lt_of_le hj2Lt hg1p
                    rename_i m3 pk _ hpk hm3
                    clear_value m3
                    have hpreL : (btL.take g0.toNat).length = g0.toNat :=
                      List.length_take_of_le (hbtLL.symm ▸ hg0Le)
                    have hm3S : SglMem probPtr stPtr ps pb st sb pk r2
                        (btL.take g0.toNat ++ btL.drop g0.toNat) R m3 :=
                      sgl_of_grad g0 (sep_cast hm3 (by ac_rfl)) hpreL hg0Le hpM
                    rw [List.take_append_drop] at hm3S
                    refine axpy_sgl_wp hAxpy rfl hm3S hVal hj2p hr2L
                      fun r3 m4 hr3L hm4 => ?_
                    sym =>
                      fsteps_nogrp
                      fjoin_same
                      · fsteps
                        tactic => exact ⟨pk, r3, hpk.trans hb2L, hr3L, hm4⟩
                      · fsteps
                · -- `diff == 0.0`
                  tactic => exact ⟨b2, r2, hb2L, hr2L, hm2⟩
            · -- Entry of `if (uniform_unb) ... else if (t_star > 0.0) ...`
              ftactic =>
                clear hm2
                sym =>
                  fsteps_nogrp
                  · -- `uniform_unb`: compute `sj` and `scale * sj`
                    fjoin_same
                    · fsteps
                    · fsteps_nogrp
                      fjoin_same
                      · fsteps
                  · -- `!uniform_unb`: `if (t_star > 0.0)`
                    fjoin_same
                    fsteps_nogrp
                    · -- `t_star > 0.0`: `bwen_vsolv_scalar_prox_step`
                      fjoin_same
                      ftactic =>
                        clear hG2
                        sym =>
                          fsteps_nogrp
                          · fjoin_same
                            · fsteps
                            · fsteps_nogrp
                              fjoin_same
                              · fsteps
                          · fjoin_same
                            · fsteps_nogrp
                              fjoin_same
                              · fsteps
                              · fsteps_nogrp
                    · -- `!(t_star > 0.0)`: `iv_clamp(0.0, lo[j2], hi[j2])`
                      fjoin_same
                      ftactic =>
                        clear hG2
                        sym => fsteps
          · -- Loop 2 exit (`!(j2 < g1)`)
            tactic => exact hQsgl maxDiff b2 r2 btL ml2 hb2L hr2L hbtLL hm2

private theorem sgl_main_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g g0 g1 gw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hBisect : Γ.Has "bwen_vsolv_sgl_bisect_t" bwenVsolvSglBisectTSpec)
    (hVal : ValidatedProb ps pb P)
    (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hg : g.toNat < if (P.ng == 0) = true then 1 else P.ng)
    (hg01 : g0.toNat < g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem)
    (hQsgl : ∀ (md : BitVec 64) (betaWs' rWs' betaTmpWs' : List (BitVec 64)) (m' : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n → betaTmpWs'.length = P.p →
      SglMem probPtr stPtr ps pb st sb betaWs' rWs' betaTmpWs' R m' → Q (md, ()) m') :
    wp Γ Q X (sglMainSub probPtr stPtr g ps.n g0 g1 gw) mem := by
  unfold sglMainSub
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hg0Le : g0.toNat ≤ P.p := Nat.le_of_lt (Nat.lt_of_lt_of_le hg01 hg1p)
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hWfMk : ∀ (b r bt : List (BitVec 64)),
      b.length = P.p → r.length = P.n → bt.length = P.p →
      VsolvBufsWf P.n P.p P.ng st { sb with betaWs := b, rWs := r, betaTmpWs := bt } :=
    fun _ _ _ hb' hr' hbt' =>
      ⟨hb', hthL, hscL, hcn2L, hcnhL, hgfL, hr', hw2nL, hbpL, hbt', hrtL⟩
  have hG0 := sgl_view_grad g0 hm0 hbtL hg0Le hpM
  have hgltEff : g.toNat < sb.gfrobWs.length := hgfL.symm ▸ hg
  sym =>
    fsteps_nogrp
    · -- `iv_is_finite(Lg)` and `Lg < 0.0` -> `return 0.0`
      tactic => exact hQsgl 0#64 sb.betaWs sb.rWs sb.betaTmpWs mem hbL hrL hbtL hm0
    · ftactic => {
      clear hgfL
      -- Loop 1: `while (j < g1)` (mutates only `betaTmpWs`)
      refine wp_loop_inv (ts := [.bool, .bool, f64, f64, i64])
        (fun (_, _, _, _, j, ()) ml =>
          g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          ∃ btL : List (BitVec 64), btL.length = P.p ∧
            SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R ml)
        (fun (_, _, _, _, j, ()) _ => g1.toNat - j.toNat)
        (fun J1 hJ1 => ?_)
        (fun J1 (unif, zbox, sSq, tHiSq, j, ()) ml hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨Nat.le_refl _, Nat.le_of_lt hg01, sb.betaTmpWs, hbtL, hm0⟩
      · rcases hinv1 with ⟨hg0j, hjg1, btL, hbtLL, hmL⟩
        have hGL := sgl_view_grad g0 hmL hbtLL hg0Le hpM
        have hdropL : (btL.drop g0.toNat).length = P.p - g0.toNat := by
          simp [List.length_drop, hbtLL]
        have hsub : (j - g0).toNat = j.toNat - g0.toNat := BitVec.toNat_sub_of_le hg0j
        clear hG0 hm0
        sym =>
          fsteps_nogrp
          · -- Loop 1 body (`j < g1`)
            fjoin_same
            · -- After `uniform_unb` check: `zero_in_box` check
              fsteps_nogrp
              fjoin_same
              · -- After `zero_in_box` check: `gj = (Lg > 0.0) ? dot(...) : 0.0`
                fsteps_nogrp
                fjoin_same
                · -- After `gj`: store `grad_neg[j - g0] = gj`, compute `sj`, `x_inf`
                  fsteps_nogrp
                  ftactic =>
                    rename_i m1 pk _ hpk hm1 _ _ _
                    clear_value m1
                    clear hGL hmL
                    sym =>
                      fjoin_same
                      · -- After `sj`: `bwen_vsolv_scalar_prox_step`
                        fsteps_nogrp
                        fjoin_same
                        · -- After `x_inf`: `t_hi_sq += x_inf*x_inf`, `j++`
                          fsteps
                          · tactic =>
                              have hjLt : j.toNat < g1.toNat := by assumption
                              exact (bv64_step_le hjLt hg1p hpM).2.1
                          · tactic =>
                              have hjLt : j.toNat < g1.toNat := by assumption
                              have hst := bv64_step_le hjLt hg1p hpM
                              have hpreL : (btL.take g0.toNat).length = g0.toNat :=
                                List.length_take_of_le (hbtLL.symm ▸ hg0Le)
                              have hm1S : SglMem probPtr stPtr ps pb st sb sb.betaWs
                                  sb.rWs (btL.take g0.toNat ++ pk) R m1 :=
                                sgl_of_grad g0 (sep_cast hm1 (by ac_rfl)) hpreL hg0Le hpM
                              exact ⟨hst.1 ▸ Nat.le_trans hg0j (Nat.le_succ _),
                                hst.2.2, btL.take g0.toNat ++ pk,
                                take_append_pk_len hbtLL hg0Le hpk, hm1S⟩
                        · -- Inside `bwen_vsolv_scalar_prox_step` (100% pure!)
                          ftactic =>
                            clear hm1
                            sym =>
                              fsteps_nogrp
                              · fjoin_same
                                · fsteps
                                · fsteps_nogrp
                                  fjoin_same
                                  · fsteps
                              · fjoin_same
                                · fsteps_nogrp
                                  fjoin_same
                                  · fsteps
                                  · fsteps_nogrp
                      · -- Entry of `sj` (`if (zj > lp) ... else if (zj < -ln) ...`)
                        fsteps_nogrp
                        fjoin_same
                        · fsteps
                · -- Entry of `(Lg > 0.0) ? bwen_vsolv_dot(...) : 0.0`
                  fsteps_nogrp
                  ftactic =>
                    have hjLt : j.toNat < g1.toNat := by assumption
                    have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
                    refine dot_sgl_wp hDot rfl hmL hVal hjp hrL fun dotVal => ?_
                    sym => fsteps
              · -- Entry of `if (prob->lo[j] > 0.0 || prob->hi[j] < 0.0)`
                fsteps_nogrp
            · -- Entry of `if (rho[j] != rho0 || is_finite(lo[j]) || is_finite(hi[j]))`
              fsteps_nogrp
          · -- Loop 1 exit (`!(j < g1)`): `s_norm, t_hi`, `if/else if` (bisect), Loop 2
            fsteps_nogrp
            fjoin_same
            · -- After `if (uniform_unb) ... else if (...) { bisect }`: Loop 2
              ftactic =>
                dsimp only
                fsplit_wp (sgl_loop2_wp hAxpy hVal hbL hrL hbtLL hg01 hg1p hmL hQsgl)
            · -- Entry of `if (uniform_unb) ... else if (...) { bisect }`
              fsteps_nogrp
              · -- `uniform_unb`
                fjoin_same
                · fsteps
              · -- `!uniform_unb`: `if (Lg > 0.0 && !(zbox && s_norm <= gw) && t_hi > 0)`
                fjoin_same
                fsteps_nogrp
                fjoin0_same
                · fsteps_nogrp
                  ftactic =>
                    have hWfL := hWfMk sb.betaWs sb.rWs btL hbL hrL hbtLL
                    refine bisect_sgl_wp hBisect (by rfl) hmL hVal hWfL hg fun tSt => ?_
                    sym => fsteps
                · fsteps
      }
    · -- `!iv_is_finite(Lg)` -> `return 0.0`
      tactic => exact hQsgl 0#64 sb.betaWs sb.rWs sb.betaTmpWs mem hbL hrL hbtL hm0

/-- `bwen_vsolv_update_group_sgl` satisfies `bwenVsolvUpdateGroupSglSpec`. -/
public theorem bwen_vsolv_update_group_sgl_wp (Γ : Env)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hElit : Γ.Has "bwen_vsolv_update_group_elitist" bwenVsolvUpdateGroupElitistSpec)
    (hBisect : Γ.Has "bwen_vsolv_sgl_bisect_t" bwenVsolvSglBisectTSpec) :
    ∀ xs m Q X, bwenVsolvUpdateGroupSglSpec xs m Q X →
      Func.wp Γ bwen_vsolv_update_group_sgl_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  unfold Func.wp bwen_vsolv_update_group_sgl_body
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
  have hWf0 := hWf
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hgBd := gPtr_bounds P g.toNat hg
  have hWfMk : ∀ (b r bt : List (BitVec 64)),
      b.length = P.p → r.length = P.n → bt.length = P.p →
      VsolvBufsWf P.n P.p P.ng st { sb with betaWs := b, rWs := r, betaTmpWs := bt } :=
    fun _ _ _ hb' hr' hbt' =>
      ⟨hb', hthL, hscL, hcn2L, hcnhL, hgfL, hr', hw2nL, hbpL, hbt', hrtL⟩
  have hQsgl : ∀ (md : BitVec 64) (betaWs' rWs' betaTmpWs' : List (BitVec 64)) (ml : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n → betaTmpWs'.length = P.p →
      SglMem probPtr stPtr ps pb st sb betaWs' rWs' betaTmpWs' R ml → Q (md, ()) ml := by
    intro md betaWs' rWs' betaTmpWs' ml hbL' hrL' hbtL' hml
    exact hQ md { sb with betaWs := betaWs', rWs := rWs', betaTmpWs := betaTmpWs' } ml
      rfl rfl rfl rfl rfl rfl rfl rfl (hWfMk _ _ _ hbL' hrL' hbtL') hml
  clear hthL hscL hcnhL hw2nL hbpL hrtL
  have hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem := hm
  have hHdr0 := sgl_view_hdr hm0
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_bwen_grp_start hm0 hVal hg fun _ g0 hg0 => ?_
      refine wp_bwen_grp_end hm0 hVal hg fun _ g1 hg1 => ?_
      refine wp_bwen_grp_weight hm0 hVal hg fun _ gw => ?_
      have hg01 : g0.toNat < g1.toNat := hg0.symm ▸ hg1.symm ▸ hgBd.1
      have hg1p : g1.toNat ≤ P.p := hg1.symm ▸ hgBd.2
      have hg0p : g0.toNat < P.p := Nat.lt_of_lt_of_le hg01 hg1p
      have hg0Le : g0.toNat ≤ P.p := Nat.le_of_lt hg0p
      clear hHdr0 hgBd hg0 hg1
      sym =>
        fsteps_nogrp
        · -- Fast path 1: `gw == 0.0` -> `bwen_vsolv_update_group_elitist(prob, st, g)`
          ftactic =>
            refine head_wp_call rfl ?_
            refine hElit _ mem _ X ⟨ps, pb, P, st, sb, R, hm0, hVal, hWf0, hg, ?_⟩
            intro md sb' m' h1 h2 h3 h4 h5 h6 h7 _ h9 hWf' hm'
            sym =>
              fsteps
              tactic => exact hQ md sb' m' h1 h2 h3 h4 h5 h6 h7 h9 hWf' hm'
        · -- Fast path 2: `!(gw == 0.0)` and `g1 - g0 == 1ULL`
          ftactic =>
            clear hQ hWf0 hWfMk hElit hBisect hgfL
            have hG0 := sgl_view_grad g0 hm0 hbtL hg0Le hpM
            sym =>
              fsteps_nogrp
              ftactic =>
                refine dot_sgl_wp hDot rfl hm0 hVal hg0p hrL fun dotVal => ?_
                sym =>
                  fsteps_nogrp
                  fjoin_same
                  · -- After `bwen_vsolv_scalar_prox_step`: `if (diff != 0.0)`
                    fsteps_nogrp
                    fjoin0 (fun ml' => SglInv probPtr stPtr ps pb P st sb R ml')
                    · -- Return `iv_abs(diff)`
                      fsteps
                      tactic =>
                        rename_i ml' hInv
                        rcases hInv with ⟨b', r', bt', hb', hr', hbt', hm'⟩
                        exact hQsgl _ b' r' bt' ml' hb' hr' hbt' hm'
                    · -- Entry of `if (diff != 0.0)`
                      fsteps_nogrp
                      · -- `diff != 0.0`: store `st->beta[g0]`, call `axpy`
                        ftactic =>
                          rename_i m1 pk _ hpk hm1
                          clear_value m1
                          have hpreL : (sb.betaTmpWs.take g0.toNat).length = g0.toNat :=
                            List.length_take_of_le (hbtL.symm ▸ hg0Le)
                          have hm1S : SglMem probPtr stPtr ps pb st sb pk sb.rWs
                              (sb.betaTmpWs.take g0.toNat ++ sb.betaTmpWs.drop g0.toNat) R m1 :=
                            sgl_of_grad g0 (sep_cast hm1 (by ac_rfl)) hpreL hg0Le hpM
                          rw [List.take_append_drop] at hm1S
                          refine axpy_sgl_wp hAxpy rfl hm1S hVal hg0p hrL fun rWs' m2 hrL' hm2 => ?_
                          sym =>
                            fsteps
                            tactic => exact ⟨pk, rWs', sb.betaTmpWs, hpk.trans hbL, hrL', hbtL, hm2⟩
                      · -- `diff == 0.0`
                        tactic => exact ⟨sb.betaWs, sb.rWs, sb.betaTmpWs, hbL, hrL, hbtL, hm0⟩
                  · -- Inside `bwen_vsolv_scalar_prox_step` (100% pure!)
                    ftactic =>
                      clear hG0 hm0
                      sym =>
                        fsteps_nogrp
                        · fjoin_same
                          · fsteps
                          · fsteps_nogrp
                            fjoin_same
                            · fsteps
                        · fjoin_same
                          · fsteps_nogrp
                            fjoin_same
                            · fsteps
                            · fsteps_nogrp
        · -- Main path: `Lg`, `rho0`, `grad_neg`, Loop 1, bisect, Loop 2
          ftactic =>
            dsimp only
            fsplit_wp (sgl_main_wp hDot hAxpy hBisect hVal hWf0 hg hg01 hg1p hm0 hQsgl)

#assert_std3 bwen_vsolv_sgl_bisect_t_wp
#assert_std3 bwen_vsolv_update_group_sgl_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2Sgl
