/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.Tier2ElitistRate`: Rate-Refined WP for `bwen_vsolv_update_group_elitist`

Refines `bwen_vsolv_update_group_elitist` (`bwen_verified_solver.h:557-608`, `<= std3`) to deliver
the unified `Tier2GroupStepOk` postcondition (exact locality, finiteness, box-feasibility, residual
drift propagation `tier2DriftBound R g0 → tier2DriftBound R g1`, sublevel headroom preservation,
quadratic block descent, and subgradient lower bound) for BWEN, Elitist, and `gw = 0` SGL blocks!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistRate

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistMath
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Rate-Refined Contract (`bwenVsolvUpdateGroupElitistRateSpec`) -/

/-- Rate-refined contract for `bwen_vsolv_update_group_elitist` delivering `Tier2GroupStepOk`
whenever `P.gKind g = .bwen ∨ P.gKind g = .elitist ∨ P.gWeight g = 0`. -/
@[expose] public def bwenVsolvUpdateGroupElitistRateSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, stPtr, g, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∃ hg : g.toNat < P.effNg,
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.betaTmpWs = sb.betaTmpWs →
        sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        ((P.gKind ⟨g.toNat, hg⟩ = .bwen ∨ P.gKind ⟨g.toNat, hg⟩ = .elitist ∨
            P.gWeight ⟨g.toNat, hg⟩ = 0) →
          Tier2GroupStepOk P ⟨g.toNat, hg⟩ sb.cn2Ws sb.gfrobWs
            sb.betaWs sb.rWs sb'.betaWs sb'.rWs) →
        Q (md, ()) m'

public theorem bwenVsolvUpdateGroupElitistRateSpec_implies {xs m Q X}
    (h : bwenVsolvUpdateGroupElitistSpec xs m Q X) :
    bwenVsolvUpdateGroupElitistRateSpec xs m Q X := by
  rcases xs with ⟨probPtr, stPtr, g, ⟨⟩⟩
  rcases h with ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  exact ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg,
    fun md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 hWf' hm' _ =>
      hQ md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 hWf' hm'⟩

/-! ## 2. Join Combinators, Group Helpers & Heap Views -/

private theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private theorem wp_join0_same_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join0_same P hbody hentry

private theorem gPtr_bounds (P : UnifiedProb) (g : Nat) (hg : g < P.effNg) :
    P.g0 ⟨g, hg⟩ < P.g1 ⟨g, hg⟩ ∧ P.g1 ⟨g, hg⟩ ≤ P.p :=
  ⟨P.hgPtrMono ⟨g, hg⟩, P.g1_le_p ⟨g, hg⟩⟩

private theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  cases h : P.ng with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hne
  | succ _ => exact Nat.succ_pos _

private theorem valid_grp_all {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    let gF : Fin P.effNg := ⟨g.toNat, hg⟩
    (ps.nGroups = 0#64 →
      (0#64 : BitVec 64).toNat = P.g0 gF ∧ ps.p.toNat = P.g1 gF ∧
      P.gKind gF = .bwen ∧ P.gWeight gF = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < P.ng ∧ g.toNat < pb.gPtrWs.length ∧ g.toNat + 1 < pb.gPtrWs.length ∧
      g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
      (g + 1#64).toNat = g.toNat + 1 ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 gF ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 gF ∧
      decodeBlockKind (pb.gKindWs.getD g.toNat 0#32).toNat = some (P.gKind gF) ∧
      f64IsFinite (pb.gWws.getD g.toNat 0#64) = true ∧
      f64ValRat (pb.gWws.getD g.toNat 0#64) = P.gWeight gF) := by
  intro gF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    have hG0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hP0
    have hc : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [gF, hg0])
    have hs : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg
      simp only [hP0, beq_self_eq_true, ↓reduceIte, Fin.val_succ, gF, hg0]
    exact ⟨by unfold UnifiedProb.g0; rw [hc, P.hgPtr0]; rfl,
      by unfold UnifiedProb.g1; rw [hs, P.hgPtrLast, hPp],
      (hG0.2.2 gF).1, (hG0.2.2 gF).2⟩
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
    have hGpos := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    have hpM := P.hp.2; have hngP := P.hng
    have hadd : (g + 1#64).toNat = g.toNat + 1 :=
      bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
    have hkd := hGpos.2 gF
    exact ⟨hglt, by omega, by omega, by omega, by omega, hadd,
      hGpos.1 gF.castSucc, hGpos.1 gF.succ, hkd.1, hkd.2.1, hkd.2.2⟩

private theorem col_addr_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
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

private theorem col_fit {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega

private theorem colSlice_getD {xWs : List (BitVec 64)} {off n : Nat}
    (hb : off + n ≤ xWs.length) (i : Fin n) :
    ((xWs.drop off).take n).getD i.val 0#64 = xWs.getD (off + i.val) 0#64 := by
  rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
    getElem_eq_getD xWs 0#64 (by omega) rfl]

private def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

private def BwenVsolvStateTail (stPtr : BitVec 64) (st : BwenVsolvStateStruct) : Mem 64 → Prop :=
  BwenCertOutMem stPtr st.cert ⋆
  cell64 (stPtr + 80#64) st.pTheta ⋆ cell64 (stPtr + 88#64) st.pScreen ⋆
  cell64 (stPtr + 104#64) st.pColNormHi ⋆ cell64 (stPtr + 112#64) st.pGrpFrob ⋆
  cell64 (stPtr + 128#64) st.pWork2n ⋆ cell64 (stPtr + 136#64) st.pBetaPrev ⋆
  cell64 (stPtr + 144#64) st.pBetaTmp ⋆ cell64 (stPtr + 152#64) st.pRTmp ⋆
  cell64 (stPtr + 160#64) st.iters

private theorem bwenVsolvStateMem_split_elitist (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st =
      (cell64 (stPtr + 72#64) st.pBeta ⋆ cell64 (stPtr + 96#64) st.pColNorm2 ⋆
       cell64 (stPtr + 120#64) st.pR ⋆ BwenVsolvStateTail stPtr st) := by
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

private def ElitistMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (betaWs rWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs := rWs } ⋆ R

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
  rw [bwenVsolvStateMem_split_elitist]; exact sep_cast hm (by ac_rfl)

private theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  rw [col_addr_eq hVal hj]; unfold ProbMem at hm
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

private theorem dot_elitist_rate_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, st.pR, ps.n, ()))
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ r : BitVec 64,
      ((∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true) →
        let absDot := finSum (fun i : Fin P.n =>
          (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs)
        2 * absDot + 2 * (P.n : Rat) * eta64 < pow2Z 900 →
        f64IsFinite r = true ∧
        (f64ValRat r - dot (P.col ⟨j.toNat, hj⟩)
          (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
          2 * (P.n : Rat) * u64 * absDot + 2 * (P.n : Rat) * eta64) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call "bwen_vsolv_dot" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, rWs,
    ElitistMem probPtr stPtr ps pb st sb betaWs rWs R, hm, ?_, ?_, ?_, ?_, fun r hAcc _ => ?_⟩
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
  · refine hk r fun hrFin h900 => ?_
    have hXfin : ∀ i : Fin ps.n.toNat,
        f64IsFinite (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) = true ∧
        f64IsFinite (rWs.getD i.val 0#64) = true := fun i => by
      have hiP : i.val < P.n := hPn ▸ i.isLt
      rw [colSlice_getD hfit ⟨i.val, hiP⟩]
      exact ⟨(hX ⟨i.val, hiP⟩ ⟨j.toNat, hj⟩).1, hrFin ⟨i.val, hiP⟩⟩
    have hEqAbs : finSum (fun i : Fin ps.n.toNat =>
          (f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) *
            f64ValRat (rWs.getD i.val 0#64)).abs) =
        finSum (fun i : Fin P.n =>
          (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) := by
      have aux : ∀ (m : Nat) (hm : m = P.n)
          (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only
        rw [colSlice_getD hfit ⟨i.val, hPn ▸ i.isLt⟩, (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hEqDot : dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64))
          (fun i => f64ValRat (rWs.getD i.val 0#64)) =
        dot (P.col ⟨j.toNat, hj⟩) (fun i => f64ValRat (rWs.getD i.val 0#64)) := by
      unfold dot UnifiedProb.col
      have aux : ∀ (m : Nat) (hm : m = P.n)
          (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only
        rw [colSlice_getD hfit ⟨i.val, hPn ▸ i.isLt⟩, (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hres := hAcc (hPn.symm ▸ hnM) hXfin (by rw [hEqAbs, hPn]; exact h900)
    rw [hEqDot, hEqAbs, hPn] at hres
    exact ⟨hres.1, hres.2.1⟩

private theorem axpy_elitist_rate_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {probPtr stPtr j scale : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, i64]}
    {k : Tup Val [] → Expr Val Cont rs}
    (hargs : vals args = (st.pR, ps.pX + j * ps.n * 8#64, scale, ps.n, ()))
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ (rWs' : List (BitVec 64)) (m' : Mem 64),
      rWs'.length = P.n →
      ElitistMem probPtr stPtr ps pb st sb betaWs rWs' R m' →
      (∀ i : Fin P.n, f64IsFinite scale = true → f64IsFinite (rWs.getD i.val 0#64) = true →
        rWs'.getD i.val 0#64 =
          f64Fma scale (pb.xWs.getD (j.toNat * P.n + i.val) 0#64) (rWs.getD i.val 0#64)) →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call "bwen_vsolv_axpy" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
    rw [col_addr_eq hVal hj]; unfold ElitistMem ProbMem VsolvStateMem at hm
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
    dsimp only [Rrest]; exact sep_cast hm (by ac_rfl)
  refine head_wp_call hargs ?_
  refine hAxpy _ m _ X ⟨rWs, (pb.xWs.drop (j.toNat * P.n)).take P.n, Rrest, hmAx,
    by omega, by simp [List.length_take, List.length_drop, hPn]; omega,
    by unfold bwenMaxDim at hnM; omega, fun rWs' m' hrL' hm' hFma => ?_⟩
  have hmRe : ElitistMem probPtr stPtr ps pb st sb betaWs rWs' R m' := by
    rw [col_addr_eq hVal hj] at hm'; unfold ElitistMem ProbMem VsolvStateMem
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit]
    dsimp only [Rrest] at hm'; exact sep_cast hm' (by ac_rfl)
  refine hk rWs' m' (by omega) hmRe fun i hscF hrF => ?_
  have h1 := hFma ⟨i.val, hPn.symm ▸ i.isLt⟩ hscF
    (by rw [colSlice_getD hfit i]; exact (hX i ⟨j.toNat, hj⟩).1) hrF
  rwa [colSlice_getD hfit i] at h1

/-! ## 3. Exact Inline Group-Accessor Join Lemmas -/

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
    sym => fsteps; tactic => exact ((valid_grp_all hVal hg).1 hng0).1
  · obtain ⟨_, h1, _, _, _, _, hEq, _, _, _, _⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := elitist_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]; exact hEq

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
    sym => fsteps; tactic => exact ((valid_grp_all hVal hg).1 hng0).2.1
  · obtain ⟨_, _, h2, _, _, hadd, _, hEq, _, _, _⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := elitist_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]; exact hEq

private theorem wp_bwen_grp_kind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont rs}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i32]) (kd : BitVec 32),
      decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hg⟩) →
      wp Γ Q X (k (J, ()) (kd, ())) m) :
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
  refine wp_join_same (fun (kd, ()) => decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hg⟩))
    (fun J (kd, ()) h => hk J kd h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := elitist_view_hdr hm
    sym =>
      fsteps
      tactic => rw [((valid_grp_all hVal hg).1 hng0).2.2.1]; rfl
  · obtain ⟨_, _, _, h3, _, _, _, _, hKd, _, _⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := elitist_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [getElem_eq_getD pb.gKindWs 0#32 (by omega) rfl]; exact hKd

private theorem wp_bwen_grp_weight {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : ElitistMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [f64]) (gw : BitVec 64),
      (f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩) →
      wp Γ Q X (k (J, ()) (gw, ())) m) :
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
  refine wp_join_same
    (fun (gw, ()) => f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩)
    (fun J (gw, ()) h => hk J gw h) (fun J hJ => ?_)
  by_cases hng0 : ps.nGroups = 0#64
  · have hH := elitist_view_hdr hm
    sym =>
      fsteps
      tactic =>
        exact ⟨f64IsFinite_zero, by
          rw [((valid_grp_all hVal hg).1 hng0).2.2.2]; exact f64ValRat_zero⟩
  · obtain ⟨_, _, _, _, h4, _, _, _, _, hF, hV⟩ := (valid_grp_all hVal hg).2 hng0
    have hmP := elitist_view_grp_pos hm hng0
    sym =>
      fsteps
      tactic =>
        rw [getElem_eq_getD pb.gWws 0#64 (by omega) rfl]; exact ⟨hF, hV⟩

/-! ## 4. Pure Loop-2 Invariant & Transition Helpers (Outside `sym =>`) -/

private def ElitistRateLoop2Inv (P : UnifiedProb) (gF : Fin P.effNg)
    (cn2Ws betaWs0 rWs0 betaCur rCur : List (BitVec 64)) (sG : BitVec 64) (j : Nat) : Prop :=
  (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < j) →
    betaCur.getD c.val 0#64 = betaWs0.getD c.val 0#64) ∧
  ((P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
    ∀ (R : Tier2BlockRegime P) (sInit : Fin P.effNg → Rat),
      ColNorm2Tier2Ok P cn2Ws →
      let β0 : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
      let βCur : RVec P.p := fun c => f64ValRat (betaCur.getD c.val 0#64)
      (∀ c : Fin P.p, f64IsFinite (betaWs0.getD c.val 0#64) = true) →
      (∀ i : Fin P.n, f64IsFinite (rWs0.getD i.val 0#64) = true) →
      (∀ i : Fin P.n, (f64ValRat (rWs0.getD i.val 0#64) - P.res β0 i).abs ≤
        tier2DriftBound R (P.g0 gF)) →
      Tier2Headroom R (P.g1 gF - P.g0 gF) 1 β0 sInit →
      (∀ c : Fin P.p, f64IsFinite (betaCur.getD c.val 0#64) = true) ∧
      (∀ i : Fin P.n, f64IsFinite (rCur.getD i.val 0#64) = true) ∧
      (∀ i : Fin P.n, (f64ValRat (rCur.getD i.val 0#64) - P.res βCur i).abs ≤
        tier2DriftBound R j) ∧
      (0 < P.elitistEffWeight gF →
        f64IsFinite sG = true ∧ 0 ≤ f64ValRat sG ∧
        (f64ValRat sG - P.blockL1 gF βCur).abs ≤ sgDriftBound R (P.g1 gF - P.g0 gF) (j - P.g0 gF)) ∧
      ∃ (sCur : Fin P.effNg → Rat) (wBlk : RVec P.p) (hat : Fin P.p → RVec P.p),
        (∀ g' : Fin P.effNg, g' ≠ gF → sCur g' = sInit g') ∧
        Tier2Headroom R (P.g1 gF - j) 1 βCur sCur ∧
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < j →
          (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
          (βCur c - wBlk c).abs ≤ R.ε_blk) ∧
        (∀ (t c : Fin P.p), P.g0 gF ≤ t.val → t.val < j →
          (c.val < t.val → hat t c = βCur c) ∧
          (c = t → hat t c = wBlk t) ∧
          (t.val < c.val → hat t c = β0 c)) ∧
        (∀ (t : Fin P.p) (z : Rat), P.g0 gF ≤ t.val → t.val < j →
          loSat (P.lo t) z ∧ hiSat (P.hi t) z →
          P.penCoord t z - P.penCoord t (wBlk t) +
            P.elitistEffWeight gF * P.blockL1 gF (hat t) * (z.abs - (wBlk t).abs) ≥
          P.corr (hat t) t * (z - wBlk t) + (P.rho t / 2) * ratSq (z - wBlk t)) ∧
        P.unifiedObj βCur sCur ≤
          P.unifiedObj β0 sInit + ((j - P.g0 gF : Nat) : Rat) * R.E_step_blk ∧
        rangeSum (P.g0 gF) j (fun c => ratSq (βCur c - β0 c)) ≤
          (4 / R.ρMin) * (P.unifiedObj β0 sInit - P.unifiedObj βCur sCur) +
          ((j - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk))

private theorem elitist_loop2_init_pure {P : UnifiedProb} (gF : Fin P.effNg)
    {cn2Ws betaWs rWs : List (BitVec 64)} {sG : BitVec 64}
    (hsGInit : ∀ (R : Tier2BlockRegime P),
      (P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
      0 < P.elitistEffWeight gF →
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) →
      (∀ c : Fin P.p, (f64ValRat (betaWs.getD c.val 0#64)).abs ≤ R.M_β) →
      f64IsFinite sG = true ∧ 0 ≤ f64ValRat sG ∧
      (f64ValRat sG - P.blockL1 gF (fun c => f64ValRat (betaWs.getD c.val 0#64))).abs ≤
        sgDriftBound R (P.g1 gF - P.g0 gF) 0) :
    ElitistRateLoop2Inv P gF cn2Ws betaWs rWs betaWs rWs sG (P.g0 gF) := by
  refine ⟨fun _ _ => rfl, fun hkind R sInit _ hβFin hrFin hrDrift hHead => ?_⟩
  refine ⟨hβFin, hrFin, hrDrift, fun hpos =>
    by rw [Nat.sub_self]; exact hsGInit R hkind hpos hβFin (fun c => tier2Headroom_abs_le hHead c),
    sInit, fun _ => 0, fun _ _ => 0, fun _ _ => rfl, hHead,
    fun _ h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 => absurd h2 (by omega),
    fun _ _ h1 h2 => absurd h2 (by omega), ?_, ?_⟩
  · rw [Nat.sub_self]; change _ ≤ _ + (0 : Rat) * _; grind
  · rw [Nat.sub_self]
    have h0 : rangeSum (P.g0 gF) (P.g0 gF) (fun c : Fin P.p =>
        ratSq (f64ValRat (betaWs.getD c.val 0#64) - f64ValRat (betaWs.getD c.val 0#64))) = 0 := by
      unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun c => by
        simp [show ¬(P.g0 gF ≤ c.val ∧ c.val < P.g0 gF) by omega]), finSum_zero]
    rw [h0]; change (0 : Rat) ≤ _ + (0 : Rat) * _; grind

private theorem elitist_loop2_step_transition {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} (gF : Fin P.effNg) (jF : Fin P.p)
    (hVal : ValidatedProb ps pb P) (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    {cn2Ws betaWs0 rWs0 betaCur rCur betaCur' rCur' : List (BitVec 64)}
    {effGw sG sOther dotJ a1 aJ lj2b cJ addL1 lpEff lnEff newB diff sG' : BitVec 64}
    (hbL : betaCur.length = P.p)
    (heffF : f64IsFinite effGw = true)
    (heffV : (P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
      f64ValRat effGw = P.elitistEffWeight gF)
    (hInv : ElitistRateLoop2Inv P gF cn2Ws betaWs0 rWs0 betaCur rCur sG jF.val)
    (hsO : ∀ (R : Tier2BlockRegime P),
      (P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
      0 < P.elitistEffWeight gF →
      (∀ c : Fin P.p, f64IsFinite (betaCur.getD c.val 0#64) = true) →
      (∀ c : Fin P.p, (f64ValRat (betaCur.getD c.val 0#64)).abs ≤ R.M_β) →
      f64IsFinite sG = true → 0 ≤ f64ValRat sG →
      (f64ValRat sG - P.blockL1 gF (fun c => f64ValRat (betaCur.getD c.val 0#64))).abs ≤
        sgDriftBound R (P.g1 gF - P.g0 gF) (jF.val - P.g0 gF) →
      f64IsFinite sOther = true ∧ 0 ≤ f64ValRat sOther ∧
      (f64ValRat sOther -
        P.elitistOtherL1 gF (fun c => f64ValRat (betaCur.getD c.val 0#64)) jF).abs ≤
        sgDriftBound R (P.g1 gF - P.g0 gF) (jF.val - P.g0 gF) +
          2 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64 * R.M_β + eta64 ∧
      (f64ValRat sOther -
        P.elitistOtherL1 gF (fun c => f64ValRat (betaCur.getD c.val 0#64)) jF).abs ≤ R.δ_sg)
    (hsOZero : (P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
      P.elitistEffWeight gF = 0 → sOther = 0#64)
    (hDot : (∀ i : Fin P.n, f64IsFinite (rCur.getD i.val 0#64) = true) →
      let absDot := finSum (fun i : Fin P.n => (P.X i jF * f64ValRat (rCur.getD i.val 0#64)).abs)
      2 * absDot + 2 * (P.n : Rat) * eta64 < pow2Z 900 →
      f64IsFinite dotJ = true ∧
      (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rCur.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 * absDot + 2 * (P.n : Rat) * eta64)
    (ha1Rel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (cn2Ws.getD jF.val 0#64)) (unpackFloat .d (pb.rhoWs.getD jF.val 0#64))) a1)
    (haJRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a1) (unpackFloat .d effGw)) aJ)
    (hlj2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (cn2Ws.getD jF.val 0#64)) (unpackFloat .d (betaCur.getD jF.val 0#64))) lj2b)
    (hcJRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d dotJ) (unpackFloat .d lj2b)) cJ)
    (haddL1Rel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d effGw) (unpackFloat .d sOther)) addL1)
    (hlpEffRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (pb.lpWs.getD jF.val 0#64)) (unpackFloat .d addL1)) lpEff)
    (hlnEffRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (pb.lnWs.getD jF.val 0#64)) (unpackFloat .d addL1)) lnEff)
    (hProx : ProxInputsOptGood cJ aJ lpEff lnEff
        (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64) →
      newB = vsolvScalarProxStep cJ aJ lpEff lnEff
        (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64))
    (hdiffRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d newB) (unpackFloat .d (betaCur.getD jF.val 0#64))) diff)
    (hBetaUpd : (fcmpLeaf .ne .d diff 0#64 = true → betaCur' = betaCur.set jF.val newB) ∧
      (fcmpLeaf .ne .d diff 0#64 = false → betaCur' = betaCur))
    (hResUpd : (fcmpLeaf .ne .d diff 0#64 = true →
      ∀ i : Fin P.n, f64IsFinite (diff ^^^ ivSignMask) = true →
        f64IsFinite (rCur.getD i.val 0#64) = true →
        rCur'.getD i.val 0#64 = f64Fma (diff ^^^ ivSignMask)
          (pb.xWs.getD (jF.val * P.n + i.val) 0#64) (rCur.getD i.val 0#64)) ∧
      (fcmpLeaf .ne .d diff 0#64 = false → rCur' = rCur))
    (hsGUpd : (fcmpLeaf .ne .d diff 0#64 = true → fcmpLeaf .gt .d effGw 0#64 = true →
      floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d sOther)
        (unpackFloat .d (newB &&& 0x7FFFFFFFFFFFFFFF#64))) sG') ∧
      (fcmpLeaf .ne .d diff 0#64 = false → sG' = sG)) :
    ElitistRateLoop2Inv P gF cn2Ws betaWs0 rWs0 betaCur' rCur' sG' (jF.val + 1) := by
  have hLoc' : ∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < jF.val + 1) →
      betaCur'.getD c.val 0#64 = betaWs0.getD c.val 0#64 := by
    intro c hc
    have hne : c.val ≠ jF.val := fun h => hc ⟨by omega, by omega⟩
    have hprev := hInv.1 c (by omega)
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · rw [hBetaUpd.1 hd, getD_set_ne betaCur jF.val c.val newB 0#64 hne, hprev]
    · rw [hBetaUpd.2 (Bool.eq_false_iff.mpr hd), hprev]
  refine ⟨hLoc', fun hkind R sInit hcn2 hβ0Fin hr0Fin hr0Drift hHead0 => ?_⟩
  let β0 : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
  obtain ⟨hβCurFin, hrCurFin, hrCurDrift, hsGCur, sCur, wBlk, hat, hsCurEq, hHeadCur,
    hwProps, hHatAg, hHatSub, hObjCur, hDescCur⟩ :=
    hInv.2 hkind R sInit hcn2 hβ0Fin hr0Fin hr0Drift hHead0
  let βCur : RVec P.p := fun c => f64ValRat (betaCur.getD c.val 0#64)
  have hβCurBd : ∀ c : Fin P.p, (βCur c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHeadCur c
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdotPre :=
    tier2_dot_precond_corr R (j := jF) (Nat.le_of_lt jF.isLt) hβCurBd hrCurDrift
  have ⟨hdotF, hdotErr⟩ := hDot hrCurFin hdotPre.2.1
  have ⟨hsOF, hsONN, hsOErr⟩ : f64IsFinite sOther = true ∧ 0 ≤ f64ValRat sOther ∧
      (0 < P.elitistEffWeight gF →
        (f64ValRat sOther - P.elitistOtherL1 gF βCur jF).abs ≤ R.δ_sg) := by
    by_cases hpos : 0 < P.elitistEffWeight gF
    · have ⟨hf, hnn, hb⟩ := hsGCur hpos
      have ⟨h1, h2, _, h4⟩ := hsO R hkind hpos hβCurFin hβCurBd hf hnn hb
      exact ⟨h1, h2, fun _ => h4⟩
    · have h0 : P.elitistEffWeight gF = 0 := by have := P.elitistEffWeight_nonneg gF; grind
      rw [hsOZero hkind h0]
      exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero]; decide, fun h => absurd h hpos⟩
  have hstep := elitist_coord_step_pure R gF hkind jF hj0 hj1 hcn2 hβCurFin hrCurFin hrCurDrift
    hHeadCur heffF (heffV hkind) hsOF hsONN hsOErr hC.2.2.2.2.1 hC.2.2.2.2.2.1
    hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2
    (fun i => hX i jF) hdotF hdotErr
  rcases hstep with ⟨⟨ha1NN, _, haJNN, hlj2bNN, _, hcJNN, haddL1NN, _, hlpEffNN, hlnEffNN⟩,
    hProxGood, hnewF, ⟨htJAbs, htJLo, htJHi, hnewErrBlk⟩,
    ⟨sNext, hsNextEq, hHeadNext, hObjStep, hDescStep⟩,
    ⟨hdiffNN, hdiffF, hdiffZ, hAxStep⟩⟩
  have ha1Eq : a1 = f64Add (cn2Ws.getD jF.val 0#64) (pb.rhoWs.getD jF.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan ha1Rel ha1NN
  rw [ha1Eq] at haJRel
  have haJEq : aJ = f64Add (f64Add (cn2Ws.getD jF.val 0#64) (pb.rhoWs.getD jF.val 0#64)) effGw :=
    floatResultRel_eq_pack_of_res_not_nan haJRel haJNN
  have hlj2bEq : lj2b = f64Mul (cn2Ws.getD jF.val 0#64) (betaCur.getD jF.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan hlj2bRel hlj2bNN
  rw [hlj2bEq] at hcJRel
  have hcJEq : cJ = f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaCur.getD jF.val 0#64)) :=
    floatResultRel_eq_pack_of_res_not_nan hcJRel hcJNN
  have haddL1Eq : addL1 = f64Mul effGw sOther :=
    floatResultRel_eq_pack_of_res_not_nan haddL1Rel haddL1NN
  rw [haddL1Eq] at hlpEffRel hlnEffRel
  have hlpEffEq : lpEff = f64Add (pb.lpWs.getD jF.val 0#64) (f64Mul effGw sOther) :=
    floatResultRel_eq_pack_of_res_not_nan hlpEffRel hlpEffNN
  have hlnEffEq : lnEff = f64Add (pb.lnWs.getD jF.val 0#64) (f64Mul effGw sOther) :=
    floatResultRel_eq_pack_of_res_not_nan hlnEffRel hlnEffNN
  have hnewEq : newB = vsolvScalarProxStep
      (f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaCur.getD jF.val 0#64)))
      (f64Add (f64Add (cn2Ws.getD jF.val 0#64) (pb.rhoWs.getD jF.val 0#64)) effGw)
      (f64Add (pb.lpWs.getD jF.val 0#64) (f64Mul effGw sOther))
      (f64Add (pb.lnWs.getD jF.val 0#64) (f64Mul effGw sOther))
      (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64) := by
    rw [← hcJEq, ← haJEq, ← hlpEffEq, ← hlnEffEq]
    exact hProx (by rw [hcJEq, haJEq, hlpEffEq, hlnEffEq]; exact hProxGood)
  rw [hnewEq] at hdiffRel
  have hdiffEq : diff = f64Sub
      (vsolvScalarProxStep
        (f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaCur.getD jF.val 0#64)))
        (f64Add (f64Add (cn2Ws.getD jF.val 0#64) (pb.rhoWs.getD jF.val 0#64)) effGw)
        (f64Add (pb.lpWs.getD jF.val 0#64) (f64Mul effGw sOther))
        (f64Add (pb.lnWs.getD jF.val 0#64) (f64Mul effGw sOther))
        (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64))
      (betaCur.getD jF.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan hdiffRel hdiffNN
  have hnewF' : f64IsFinite newB = true := hnewEq ▸ hnewF
  have hdiffF' : f64IsFinite diff = true := hdiffEq ▸ hdiffF
  have hβNextEq : (fun c : Fin P.p => f64ValRat (betaCur'.getD c.val 0#64)) =
      setCoord βCur jF (f64ValRat newB) := by
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · rw [hBetaUpd.1 hd]; exact setCoord_of_getD_update betaCur jF newB hbL
    · have hneF := Bool.eq_false_iff.mpr hd
      have hd0 : f64ValRat diff = 0 := by
        by_cases hz : f64ValRat diff = 0
        · exact hz
        · exact absurd ((fcmpLeaf_ne_zero_iff hdiffF').mpr hz) hd
      have heqVal : f64ValRat newB = f64ValRat (betaCur.getD jF.val 0#64) := by
        rw [hnewEq]; exact hdiffZ.mp (by rw [← hdiffEq]; exact hd0)
      rw [hBetaUpd.2 hneF]
      funext c; unfold setCoord; split
      · next h => subst h; exact heqVal.symm
      · rfl
  have hβNextAt : ∀ c : Fin P.p, f64ValRat (betaCur'.getD c.val 0#64) =
      setCoord βCur jF (f64ValRat newB) c := fun c => congrFun hβNextEq c
  have hβNextFin : ∀ c : Fin P.p, f64IsFinite (betaCur'.getD c.val 0#64) = true := by
    intro c
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · rw [hBetaUpd.1 hd]
      by_cases hcj : c.val = jF.val
      · rw [hcj, getD_set_self betaCur jF.val newB 0#64 (hbL.symm ▸ jF.isLt)]; exact hnewF'
      · rw [getD_set_ne betaCur jF.val c.val newB 0#64 hcj]; exact hβCurFin c
    · rw [hBetaUpd.2 (Bool.eq_false_iff.mpr hd)]; exact hβCurFin c
  have hrNextAll : ∀ i : Fin P.n, f64IsFinite (rCur'.getD i.val 0#64) = true ∧
      (f64ValRat (rCur'.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaCur'.getD c.val 0#64)) i).abs ≤
        tier2DriftBound R (jF.val + 1) := by
    intro i; rw [hβNextEq, hnewEq]
    have hri := hAxStep i
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · have hdNe0 : f64ValRat diff ≠ 0 := (fcmpLeaf_ne_zero_iff hdiffF').mp hd
      have hnegF : f64IsFinite (diff ^^^ ivSignMask) = true := by
        rw [ivSignMask, f64IsFinite_fneg]; exact hdiffF'
      rw [hResUpd.1 hd i hnegF (hrCurFin i), hdiffEq]
      rw [hdiffEq] at hdNe0
      simp only [hdNe0, ↓reduceIte] at hri; exact hri
    · have hneF := Bool.eq_false_iff.mpr hd
      have hd0 : f64ValRat diff = 0 := by
        by_cases hz : f64ValRat diff = 0
        · exact hz
        · exact absurd ((fcmpLeaf_ne_zero_iff hdiffF').mpr hz) hd
      rw [hResUpd.2 hneF]
      rw [hdiffEq] at hd0
      simp only [hd0, ↓reduceIte] at hri; exact hri
  have hsGNext : 0 < P.elitistEffWeight gF →
      f64IsFinite sG' = true ∧ 0 ≤ f64ValRat sG' ∧
      (f64ValRat sG' - P.blockL1 gF (fun c => f64ValRat (betaCur'.getD c.val 0#64))).abs ≤
        sgDriftBound R (P.g1 gF - P.g0 gF) (jF.val + 1 - P.g0 gF) := by
    intro hpos
    have hsubEq : jF.val + 1 - P.g0 gF = (jF.val - P.g0 gF) + 1 := by omega
    rw [hsubEq, hβNextEq]
    have ⟨hfG, hnnG, hbG⟩ := hsGCur hpos
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · have heffGt : fcmpLeaf .gt .d effGw 0#64 = true :=
        (fcmpLeaf_gt_zero_iff heffF).mpr (by rw [heffV hkind]; exact hpos)
      have ⟨hsOF2, hsONN2, hsOErr2, hsOδ2⟩ := hsO R hkind hpos hβCurFin hβCurBd hfG hnnG hbG
      have hnewBd : (f64ValRat newB).abs ≤ R.M_β := by
        have h := tier2Headroom_abs_le hHeadNext jF
        unfold setCoord at h; rw [← hnewEq] at h; simpa using h
      have hsgU := elitist_sg_update_pure R gF hj0 hj1 (show jF.val - P.g0 gF < P.g1 gF - P.g0 gF
        by omega) hβCurBd hsOF2 hsONN2 hsOErr2 hsOδ2 hnewF' hnewBd
      have hsG'Eq := floatResultRel_eq_pack_of_res_not_nan (hsGUpd.1 hd heffGt) hsgU.1
      rw [hsG'Eq]; exact hsgU.2
    · have hneF := Bool.eq_false_iff.mpr hd
      rw [hsGUpd.2 hneF]
      have hd0 : f64ValRat diff = 0 := by
        by_cases hz : f64ValRat diff = 0
        · exact hz
        · exact absurd ((fcmpLeaf_ne_zero_iff hdiffF').mpr hz) hd
      have heqVal : f64ValRat newB = βCur jF := by
        rw [hnewEq]; exact hdiffZ.mp (by rw [← hdiffEq]; exact hd0)
      have hsame : setCoord βCur jF (f64ValRat newB) = βCur := by
        funext c; unfold setCoord; split
        · next h => subst h; exact heqVal
        · rfl
      rw [hsame]
      exact ⟨hfG, hnnG, Rat.le_trans hbG (sgDriftBound_mono R (Nat.le_succ _))⟩
  let tJ := P.elitistCoordTarget gF βCur jF
  let wBlk' : RVec P.p := fun c => if c = jF then tJ else wBlk c
  let hat' : Fin P.p → RVec P.p := fun t => if t = jF then setCoord βCur jF tJ else hat t
  refine ⟨hβNextFin, fun i => (hrNextAll i).1, fun i => (hrNextAll i).2, hsGNext,
    sNext, wBlk', hat', fun g' hg' => (hsNextEq g' hg').trans (hsCurEq g' hg'),
    by rw [hβNextEq, hnewEq]; exact hHeadNext, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc0 hc1
    by_cases heq : c = jF
    · subst heq; simp only [wBlk', ↓reduceIte, hβNextAt c]
      have hset : setCoord βCur c (f64ValRat newB) c = f64ValRat newB := by unfold setCoord; simp
      rw [hset, hnewEq]; exact ⟨htJAbs, htJLo, htJHi, hnewErrBlk⟩
    · have hlt : c.val < jF.val := by have : c.val ≠ jF.val := fun h => heq (Fin.ext h); omega
      simp only [wBlk', heq, ↓reduceIte, hβNextAt c]
      have hset : setCoord βCur jF (f64ValRat newB) c = βCur c := by unfold setCoord; simp [heq]
      rw [hset]; exact hwProps c hc0 hlt
  · intro t c ht0 ht1
    by_cases htj : t = jF
    · subst htj; simp only [hat', wBlk', ↓reduceIte, hβNextAt c]
      refine ⟨fun hlt => ?_, fun hct => ?_, fun hgt => ?_⟩
      · have hne : c ≠ t := fun h => by subst h; omega
        unfold setCoord; simp [hne]
      · subst hct; unfold setCoord; simp
      · have hne : c ≠ t := fun h => by subst h; omega
        unfold setCoord; simp only [hne, ↓reduceIte]
        have hloc := hInv.1 c (by omega)
        dsimp only [βCur, β0]; rw [hloc]
    · have htlt : t.val < jF.val := by have : t.val ≠ jF.val := fun h => htj (Fin.ext h); omega
      simp only [hat', wBlk', htj, ↓reduceIte, hβNextAt c]
      have ⟨h1, h2, h3⟩ := hHatAg t c ht0 htlt
      refine ⟨fun hlt => ?_, h2, h3⟩
      have hne : c ≠ jF := fun h => by subst h; omega
      rw [h1 hlt]; unfold setCoord; simp only [hne, ↓reduceIte]; rfl
  · intro t z ht0 ht1 hz
    by_cases htj : t = jF
    · subst htj; simp only [hat', wBlk', ↓reduceIte]
      have hcurv : 0 < P.colSq t + P.rho t + P.elitistEffWeight gF := by
        have hcolNN : 0 ≤ P.colSq t := normSq_nonneg (P.col t)
        have := P.elitistEffWeight_nonneg gF; have := R.hrhoLo t; have := R.hρMinPos; grind
      exact P.elitist_coord_subgrad_lower gF hkind βCur hj0 hj1 hcurv hz
    · have htlt : t.val < jF.val := by have : t.val ≠ jF.val := fun h => htj (Fin.ext h); omega
      simp only [hat', wBlk', htj, ↓reduceIte]
      exact hHatSub t z ht0 htlt hz
  · have hcast : ((jF.val + 1 - P.g0 gF : Nat) : Rat) = ((jF.val - P.g0 gF : Nat) : Rat) + 1 := by
      rw [show jF.val + 1 - P.g0 gF = (jF.val - P.g0 gF) + 1 by omega]; simp [Rat.natCast_add]
    rw [hβNextEq, hnewEq, hcast]; grind
  · have hcast : ((jF.val + 1 - P.g0 gF : Nat) : Rat) = ((jF.val - P.g0 gF : Nat) : Rat) + 1 := by
      rw [show jF.val + 1 - P.g0 gF = (jF.val - P.g0 gF) + 1 by omega]; simp [Rat.natCast_add]
    have hsplit : rangeSum (P.g0 gF) (jF.val + 1)
          (fun c => ratSq (f64ValRat (betaCur'.getD c.val 0#64) - β0 c)) =
        rangeSum (P.g0 gF) jF.val (fun c => ratSq (βCur c - β0 c)) +
          ratSq (f64ValRat newB - βCur jF) := by
      unfold rangeSum
      have hc : finSum (fun c : Fin P.p =>
            if P.g0 gF ≤ c.val ∧ c.val < jF.val + 1 then
              ratSq (f64ValRat (betaCur'.getD c.val 0#64) - β0 c) else 0) =
          finSum (fun c : Fin P.p =>
            (if P.g0 gF ≤ c.val ∧ c.val < jF.val then ratSq (βCur c - β0 c) else 0) +
            (if c = jF then ratSq (f64ValRat newB - βCur jF) else 0)) :=
        finSum_congr fun c => by
          rw [hβNextAt c]
          by_cases he : c = jF
          · subst he
            have ha : P.g0 gF ≤ c.val ∧ c.val < c.val + 1 := ⟨hj0, Nat.lt_succ_self _⟩
            have hset : setCoord βCur c (f64ValRat newB) c = f64ValRat newB := by
              unfold setCoord; simp
            have hloc : βCur c = β0 c := by
              dsimp only [βCur, β0]; rw [hInv.1 c (by omega)]
            simp only [ha, hset, hloc, ↓reduceIte]; grind
          · have hne : c.val ≠ jF.val := fun h => he (Fin.ext h)
            have hset : setCoord βCur jF (f64ValRat newB) c = βCur c := by
              unfold setCoord; simp [he]
            by_cases hr : P.g0 gF ≤ c.val ∧ c.val < jF.val
            · have hr' : P.g0 gF ≤ c.val ∧ c.val < jF.val + 1 := ⟨hr.1, by omega⟩
              simp only [hr, hr', he, hset, ↓reduceIte]; grind
            · have hr' : ¬(P.g0 gF ≤ c.val ∧ c.val < jF.val + 1) := by omega
              simp only [hr, hr', he, ↓reduceIte]; grind
      rw [hc, finSum_add, finSum_ite_eq]
    rw [hsplit, hβNextEq, hnewEq, hcast]; grind

private theorem elitist_loop2_exit_pure {P : UnifiedProb} (gF : Fin P.effNg)
    {cn2Ws gfrobWs betaWs0 rWs0 betaEnd rEnd : List (BitVec 64)} {sG : BitVec 64}
    (hInv : ElitistRateLoop2Inv P gF cn2Ws betaWs0 rWs0 betaEnd rEnd sG (P.g1 gF))
    (hkind : P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) :
    Tier2GroupStepOk P gF cn2Ws gfrobWs betaWs0 rWs0 betaEnd rEnd := by
  refine ⟨hInv.1, fun R sInit hcn2 _ hβ0Fin hr0Fin hr0Drift hHead0 => ?_⟩
  let β0 : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
  let βEnd : RVec P.p := fun c => f64ValRat (betaEnd.getD c.val 0#64)
  obtain ⟨hβFin, hrFin, hrDrift, _, sEnd, wBlk, hat, hsEndEq, hHeadEnd, hwProps,
    hHatAg, hHatSub, hObjEnd, hDescEnd⟩ :=
    hInv.2 hkind R sInit hcn2 hβ0Fin hr0Fin hr0Drift hHead0
  rw [Nat.sub_self] at hHeadEnd
  have hLoc : ∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) → βEnd c = β0 c :=
    fun c hc => by dsimp only [βEnd, β0]; rw [hInv.1 c hc]
  have ⟨s', sw_g, hnb', hs'Eq, hsw, hw, hsDiff, hObj, hDesc, hOpt⟩ :=
    elitist_loop2_finish_pure R gF hkind hHead0.2.1 hLoc hHeadEnd hsEndEq hwProps hHatAg hHatSub
      hObjEnd hDescEnd
  exact ⟨hβFin, hHeadEnd.1, hrFin, hrDrift, s', wBlk, sw_g, hnb', hs'Eq, hsw, hw, hsDiff,
    hObj, hDesc, hOpt⟩

/-! ## 5. FrameCalc WP Proof for `bwen_vsolv_update_group_elitist` (`<= std3`) -/

private c0_subexpr! loop2Sub from bwen_vsolv_update_group_elitist_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! elitProxEntrySub from loop2Sub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_call "bwen_vsolv_dot", callSkip 1,
   to_group, entry]

private theorem elitist_prox_entry_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {aJ cJ lpJ lnJ loJ hiJ : BitVec 64} {Jprox : Cont [f64]} {m1 : Mem 64}
    (hJprox : ∀ xs,
      (ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ →
        xs.1 = vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ) →
      Jprox xs m1) :
    wp Γ Q X (elitProxEntrySub aJ cJ lpJ lnJ loJ hiJ (Jprox, ())) m1 := by
  unfold elitProxEntrySub
  sym =>
    fsteps_nogrp
    · -- Branch `a_j > 0.0`
      ftactic =>
        have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := by assumption
        refine wp_join_same_eb (ts := [f64])
          (fun (xUnc, ()) =>
            ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ →
              f64IsFinite xUnc = true ∧
              xUnc = (if fcmpLeaf .gt .d cJ lpJ then f64Div (f64Sub cJ lpJ) aJ
                      else if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then
                        f64Div (f64Add cJ lnJ) aJ
                      else 0#64))
          (fun Jx hJx => ?_) (fun _ (xUnc, ()) hxUnc => ?_)
        · sym =>
            fsteps_nogrp
            · tactic =>
                rename_i numSub hnumSub hqPos
                revert r hqPos; intro qPos hqPos
                intro hGood
                rcases hGood with ⟨hcF, _, _, hlpF, _, _, _, hBrP, _⟩
                have hgt : fcmpLeaf .gt .d cJ lpJ = true := by assumption
                have ⟨hsubNN, _, hdivNN, hqF⟩ := hBrP ((fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt)
                have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumSub hsubNN
                rw [hnumEq] at hqPos
                have hqEq := floatResultRel_eq_pack_of_res_not_nan hqPos hdivNN
                rw [hqEq]; simp only [hgt, ↓reduceIte]; exact ⟨hqF, trivial⟩
            · ftactic =>
                have hgtF : fcmpLeaf .gt .d cJ lpJ = false := by assumption
                refine wp_join_same_eb (ts := [f64])
                  (fun (xUnc2, ()) =>
                    ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ →
                      f64IsFinite xUnc2 = true ∧
                      xUnc2 = (if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then
                                 f64Div (f64Add cJ lnJ) aJ
                               else 0#64))
                  (fun Jx2 hJx2 => ?_) (fun _ (xUnc2, ()) hx2 => ?_)
                · sym =>
                    fsteps_nogrp
                    · tactic =>
                        rename_i numAdd hnumAdd hqNeg
                        revert r hqNeg; intro qNeg hqNeg
                        intro hGood
                        rcases hGood with ⟨hcF, _, _, _, hlnF, _, _, _, hBrN⟩
                        have hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true := by assumption
                        have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
                          rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
                        have hltR : f64ValRat cJ < -f64ValRat lnJ := by
                          have := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt
                          rwa [ivSignMask, f64ValRat_neg] at this
                        have ⟨haddNN, _, hdivNN, hqF⟩ := hBrN hltR
                        have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumAdd haddNN
                        rw [hnumEq] at hqNeg
                        have hqEq := floatResultRel_eq_pack_of_res_not_nan hqNeg hdivNN
                        rw [hqEq]; simp only [hlt, ↓reduceIte]; exact ⟨hqF, trivial⟩
                    · tactic =>
                        have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := by assumption
                        intro _; simp only [hltF, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨f64IsFinite_zero, rfl⟩
                · peel_blocks
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      intro hGood; simp only [hgtF, Bool.false_eq_true, ↓reduceIte]
                      exact hx2 hGood
        · peel_blocks
          refine wp_join_same_eb (ts := [f64])
            (fun (cl, ()) =>
              ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ →
                cl = (if fcmpLeaf .lt .d xUnc loJ then loJ
                      else if fcmpLeaf .gt .d xUnc hiJ then hiJ
                      else xUnc))
            (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
          · refine wp_join0_same_eb (¬ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ)
              (fun Jnan hJnan => ?_) (fun _ hNotGood => ?_)
            · sym =>
                fsteps_nogrp
                · tactic => intro hGood; exact not_iv_is_nan_of_fin (hxUnc hGood).1 (by assumption)
                · tactic => intro hGood; exact hGood.2.2.2.2.2.1 (by assumption)
                · tactic => intro hGood; exact hGood.2.2.2.2.2.2.1 (by assumption)
                · tactic =>
                    have hlt : fcmpLeaf .lt .d xUnc loJ = true := by assumption
                    intro _; simp only [hlt, ↓reduceIte]
                · tactic =>
                    have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                    have hgt : fcmpLeaf .gt .d xUnc hiJ = true := by assumption
                    intro _; simp only [hltF, hgt, Bool.false_eq_true, ↓reduceIte]
                · tactic =>
                    have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                    have hgtF : fcmpLeaf .gt .d xUnc hiJ = false := by assumption
                    intro _; simp only [hltF, hgtF, Bool.false_eq_true, ↓reduceIte]
            · peel_blocks; sym =>
                fsteps_nogrp; tactic => intro hGood; exact absurd hGood hNotGood
          · peel_blocks; sym =>
              fsteps_nogrp
              tactic =>
                intro hGood
                unfold vsolvScalarProxStep
                simp only [haGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [hcl hGood, (hxUnc hGood).2]
    · -- Branch `!(a_j > 0.0)`: unreachable under `ProxInputsOptGood`
      ftactic =>
        have haGtFalse : fcmpLeaf .gt .d aJ 0#64 = false := by assumption
        refine wp_join_same_eb (ts := [f64]) (fun _ => True)
          (fun Jcl0 hJcl0 => ?_) (fun _ (cl0, ()) _ => ?_)
        · refine wp_join0_same_eb True (fun Jnan0 hJnan0 => ?_) (fun _ _ => ?_)
          · sym => fsteps_nogrp <;> tactic => trivial
          · peel_blocks; sym => fsteps_nogrp; tactic => trivial
        · peel_blocks; sym =>
            fsteps_nogrp
            tactic =>
              intro hGood
              have hgt := (fcmpLeaf_gt_zero_iff hGood.2.1).mpr hGood.2.2.1
              rw [hgt] at haGtFalse; cases haGtFalse

set_option maxHeartbeats 400000 in
private theorem elitist_loop2_rate_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g0 g1 effGw sG : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (gF : Fin P.effNg)
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hVal : ValidatedProb ps pb P)
    (hbL : sb.betaWs.length = P.p) (hrL : sb.rWs.length = P.n) (hcn2L : sb.cn2Ws.length = P.p)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hg01 : P.g0 gF ≤ P.g1 gF) (hg1p : P.g1 gF ≤ P.p)
    (heffF : f64IsFinite effGw = true)
    (heffV : (P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
      f64ValRat effGw = P.elitistEffWeight gF)
    (hsGInit : ∀ (Reg : Tier2BlockRegime P),
      (P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
      0 < P.elitistEffWeight gF →
      (∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true) →
      (∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ Reg.M_β) →
      f64IsFinite sG = true ∧ 0 ≤ f64ValRat sG ∧
      (f64ValRat sG - P.blockL1 gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64))).abs ≤
        sgDriftBound Reg (P.g1 gF - P.g0 gF) 0)
    (hm0 : ElitistMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs R mem)
    (hQelit : ∀ (md : BitVec 64) (betaWs' rWs' : List (BitVec 64)) (ml : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n →
      ElitistMem probPtr stPtr ps pb st sb betaWs' rWs' R ml →
      ((P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
        Tier2GroupStepOk P gF sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs betaWs' rWs') →
      Q (md, ()) ml) :
    wp Γ Q X (loop2Sub probPtr stPtr ps.n g0 g1 effGw sG) mem := by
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
        (fun (sG2, j, _, ()) ml => P.g0 gF ≤ j.toNat ∧ j.toNat ≤ P.g1 gF ∧
          ∃ betaWsL rWsL : List (BitVec 64),
            betaWsL.length = P.p ∧ rWsL.length = P.n ∧
            ElitistMem probPtr stPtr ps pb st sb betaWsL rWsL R ml ∧
            ElitistRateLoop2Inv P gF sb.cn2Ws sb.betaWs sb.rWs betaWsL rWsL sG2 j.toNat)
        (fun (_, j, _, ()) _ => P.g1 gF - j.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (sG2, j, maxDiff, ()) ml hinv2 ih2 => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨hg0Eq ▸ Nat.le_refl _, hg0Eq.symm ▸ hg01, sb.betaWs, sb.rWs, hbL, hrL, hm0,
              hg0Eq.symm ▸ elitist_loop2_init_pure gF hsGInit⟩
      · rcases hinv2 with ⟨hjGe, hjLe, betaWsL, rWsL, hbLL, hrLL, hmL, hRateInv⟩
        have hL2 := elitist_view_loop2 hmL
        clear hm0
        sym =>
          fsteps_nogrp
          · -- Loop 2 body (`j < g1`)
            ftactic =>
              have hjLt : j.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
              have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
              let jF : Fin P.p := ⟨j.toNat, hjp⟩
              have holdEq : betaWsL[j.toNat]'(by omega) = betaWsL.getD jF.val 0#64 :=
                getElem_eq_getD betaWsL 0#64 (by omega) rfl
              refine wp_join_same_eb (ts := [f64])
                (fun (sOther, ()) =>
                  (∀ (Reg : Tier2BlockRegime P),
                    (P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
                    0 < P.elitistEffWeight gF →
                    (∀ c : Fin P.p, f64IsFinite (betaWsL.getD c.val 0#64) = true) →
                    (∀ c : Fin P.p, (f64ValRat (betaWsL.getD c.val 0#64)).abs ≤ Reg.M_β) →
                    f64IsFinite sG2 = true → 0 ≤ f64ValRat sG2 →
                    (f64ValRat sG2 -
                      P.blockL1 gF (fun c => f64ValRat (betaWsL.getD c.val 0#64))).abs ≤
                      sgDriftBound Reg (P.g1 gF - P.g0 gF) (jF.val - P.g0 gF) →
                    f64IsFinite sOther = true ∧ 0 ≤ f64ValRat sOther ∧
                    (f64ValRat sOther -
                      P.elitistOtherL1 gF (fun c => f64ValRat (betaWsL.getD c.val 0#64)) jF).abs ≤
                      sgDriftBound Reg (P.g1 gF - P.g0 gF) (jF.val - P.g0 gF) +
                        2 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64 * Reg.M_β + eta64 ∧
                    (f64ValRat sOther -
                      P.elitistOtherL1 gF (fun c => f64ValRat (betaWsL.getD c.val 0#64)) jF).abs ≤
                      Reg.δ_sg) ∧
                  ((P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
                    P.elitistEffWeight gF = 0 → sOther = 0#64))
                (fun JsO hJsO => ?_) (fun _ (sOther, ()) ⟨hsO, hsOZero⟩ => ?_)
              · -- Entry of `if (eff_gw > 0.0)` for `s_other`
                clear hL2 hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i hrawRel
                      refine wp_join_same_eb (ts := [f64])
                        (fun (cl, ()) => cl = if fcmpLeaf .lt .d r 0#64 then 0#64 else r)
                        (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
                      · sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hlt : fcmpLeaf .lt .d r 0#64 = true := by assumption
                              simp only [hlt, ↓reduceIte]; rfl
                          · tactic =>
                              have hlt : fcmpLeaf .lt .d r 0#64 = false := by assumption
                              simp only [hlt, Bool.false_eq_true, ↓reduceIte]
                      · peel_blocks
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            refine ⟨fun Reg _ _ hβF hβB hfG hnnG hbG => ?_, fun hkind h0 => ?_⟩
                            · have hsub := elitist_s_other_pure Reg gF hjGe hjLt
                                (show jF.val - P.g0 gF < P.g1 gF - P.g0 gF by
                                  dsimp only [jF]; omega)
                                hβB hfG hnnG hbG (hβF jF) rfl
                              rw [holdEq] at hrawRel
                              have hrawEq := floatResultRel_eq_pack_of_res_not_nan hrawRel hsub.1
                              rw [hcl, hrawEq]; exact hsub.2.2
                            · have hgt : fcmpLeaf .gt .d effGw 0#64 = true := by assumption
                              have hgtR := (fcmpLeaf_gt_zero_iff heffF).mp hgt
                              rw [heffV hkind, h0] at hgtR; grind
                  · tactic =>
                      refine ⟨fun Reg hkind hpos _ _ _ _ _ => ?_, fun _ _ => rfl⟩
                      have hne : fcmpLeaf .gt .d effGw 0#64 = false := by assumption
                      have hgt := (fcmpLeaf_gt_zero_iff heffF).mpr (by rw [heffV hkind]; exact hpos)
                      rw [hgt] at hne; cases hne
              · -- Body after `s_other`
                peel_blocks
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hcn2G : sb.cn2Ws[j.toNat]'(by omega) = sb.cn2Ws.getD jF.val 0#64 :=
                      getElem_eq_getD sb.cn2Ws 0#64 (by omega) rfl
                    have hrhoG : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD jF.val 0#64 :=
                      getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
                    have hlpG : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD jF.val 0#64 :=
                      getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
                    have hlnG : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD jF.val 0#64 :=
                      getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
                    have hloG : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD jF.val 0#64 :=
                      getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                    have hhiG : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD jF.val 0#64 :=
                      getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                    rename_i a1 ha1Rel haJRel
                    revert r haJRel; intro aJ haJRel
                    refine dot_elitist_rate_wp hDot rfl hmL hVal hjp hrLL fun dotVal hdotSpec => ?_
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i lj2b hlj2bRel cJ hcJRel addL1 haddL1Rel
                          lpEff hlpEffRel hlnEffRel
                        revert r hlnEffRel; intro lnEff hlnEffRel
                        rw [hcn2G, hrhoG] at ha1Rel
                        rw [hcn2G, holdEq] at hlj2bRel
                        rw [hlpG] at hlpEffRel
                        rw [hlnG] at hlnEffRel
                        refine wp_join_same_eb (ts := [f64])
                          (fun (newB, ()) =>
                            ProxInputsOptGood cJ aJ lpEff lnEff
                              (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64) →
                            newB = vsolvScalarProxStep cJ aJ lpEff lnEff
                              (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64))
                          (fun Jpr hJpr => ?_) (fun _ (newB, ()) hNewB => ?_)
                        · clear hL2 hmL
                          rw [hloG, hhiG]
                          exact elitist_prox_entry_wp hJpr
                        · peel_blocks
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i hdiffRel
                              revert r hdiffRel; intro diff hdiffRel
                              rw [holdEq] at hdiffRel
                              refine wp_join_group (ts := [f64, f64])
                                (fun (sG', _, ()) ml' =>
                                  ∃ betaWs' rWs' : List (BitVec 64),
                                    betaWs'.length = P.p ∧ rWs'.length = P.n ∧
                                    ElitistMem probPtr stPtr ps pb st sb betaWs' rWs' R ml' ∧
                                    ElitistRateLoop2Inv P gF sb.cn2Ws sb.betaWs sb.rWs
                                      betaWs' rWs' sG' (jF.val + 1))
                                (fun _ (sG', maxD', ()) ml' ⟨b', r', hb', hr', hm', hInv'⟩ => ?_)
                                (fun Jif hJif => ?_)
                              · sym =>
                                  fsteps
                                  · tactic =>
                                      have h1 := bv64_add1_toNat j
                                        (by unfold bwenMaxDim at hpM; omega)
                                      rw [h1]; omega
                                  · tactic =>
                                      have h1 := bv64_add1_toNat j
                                        (by unfold bwenMaxDim at hpM; omega)
                                      rw [h1]
                                      exact ⟨by omega, by omega, b', r', hb', hr', hm', hInv'⟩
                              · sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hdiffNe : fcmpLeaf .ne .d diff 0#64 = true :=
                                        by assumption
                                      rename_i pk hpk hpkLen hm1
                                      have hpkEq : pk = betaWsL.set jF.val newB := hpk
                                      have hm1E :
                                          ElitistMem probPtr stPtr ps pb st sb pk rWsL R _ :=
                                        elitist_of_loop2 (sep_cast hm1 (by ac_rfl))
                                      refine axpy_elitist_rate_wp hAxpy rfl hm1E hVal hjp hrLL
                                        fun rWs' m2 hrL' hm2 hFma => ?_
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_join_same_eb (ts := [f64])
                                            (fun (sG', ()) =>
                                              fcmpLeaf .gt .d effGw 0#64 = true →
                                              floatResultRel .d (UnpackedFloat.add .binary64
                                                (unpackFloat .d sOther)
                                                (unpackFloat .d (newB &&& 0x7FFFFFFFFFFFFFFF#64)))
                                                sG')
                                            (fun Jsg hJsg => ?_) (fun _ (sG', ()) hsG'Rel => ?_)
                                          · sym =>
                                              fsteps_nogrp
                                              · tactic => intro _; exact (by assumption)
                                              · tactic =>
                                                  intro hgt
                                                  have hne : fcmpLeaf .gt .d effGw 0#64 = false :=
                                                    by assumption
                                                  rw [hgt] at hne; cases hne
                                          · peel_blocks
                                            sym =>
                                              fsteps_nogrp
                                              fjoin_same
                                              · fsteps
                                                tactic =>
                                                  have hStep := elitist_loop2_step_transition gF jF
                                                    hVal hjGe hjLt hbLL heffF heffV hRateInv hsO
                                                    hsOZero
                                                    hdotSpec ha1Rel haJRel hlj2bRel hcJRel haddL1Rel
                                                    hlpEffRel hlnEffRel hNewB hdiffRel
                                                    ⟨fun _ => hpkEq,
                                                     fun h => (by rw [hdiffNe] at h; cases h)⟩
                                                    ⟨fun _ => hFma,
                                                     fun h => (by rw [hdiffNe] at h; cases h)⟩
                                                    ⟨fun _ => hsG'Rel,
                                                     fun h => (by rw [hdiffNe] at h; cases h)⟩
                                                  exact ⟨pk, rWs', by omega, hrL', hm2, hStep⟩
                                              · fsteps
                                  · tactic =>
                                      have hdiffF0 : fcmpLeaf .ne .d diff 0#64 = false :=
                                        by assumption
                                      have hStep := elitist_loop2_step_transition gF jF hVal hjGe
                                        hjLt hbLL heffF heffV hRateInv hsO hsOZero
                                        hdotSpec ha1Rel haJRel hlj2bRel hcJRel haddL1Rel hlpEffRel
                                        hlnEffRel hNewB hdiffRel
                                        ⟨fun h => (by rw [hdiffF0] at h; cases h), fun _ => rfl⟩
                                        ⟨fun h => (by rw [hdiffF0] at h; cases h), fun _ => rfl⟩
                                        ⟨fun h => (by rw [hdiffF0] at h; cases h), fun _ => rfl⟩
                                      exact ⟨betaWsL, rWsL, hbLL, hrLL, hmL, hStep⟩
          · -- Loop 2 exit (`!(j < g1)`)
            tactic =>
              have hjEq : j.toNat = P.g1 gF := by
                have hnot : ¬(j.toNat < g1.toNat) := by assumption
                omega
              rw [hjEq] at hRateInv
              exact hQelit maxDiff betaWsL rWsL ml hbLL hrLL hmL
                (fun hkind => elitist_loop2_exit_pure gF hRateInv hkind)

/-- **Rate-Refined WP Theorem for `bwen_vsolv_update_group_elitist` (`<= std3`):**
Proves `Tier2GroupStepOk` directly on `bwen_vsolv_update_group_elitist_body`. -/
public theorem bwen_vsolv_update_group_elitist_rate_wp (Γ : Env)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec) :
    ∀ xs m Q X, bwenVsolvUpdateGroupElitistRateSpec xs m Q X →
      Func.wp Γ bwen_vsolv_update_group_elitist_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  unfold Func.wp bwen_vsolv_update_group_elitist_body
  dsimp only
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hgBd := gPtr_bounds P g.toNat hg
  have hQelit : ∀ (md : BitVec 64) (betaWs' rWs' : List (BitVec 64)) (ml : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n →
      ElitistMem probPtr stPtr ps pb st sb betaWs' rWs' R ml →
      ((P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
        Tier2GroupStepOk P gF sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs betaWs' rWs') →
      Q (md, ()) ml := by
    intro md betaWs' rWs' ml hbL' hrL' hml hProg
    exact hQ md { sb with betaWs := betaWs', rWs := rWs' } ml
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨hbL', hthL, hscL, hcn2L, hcnhL, hgfL, hrL', hw2nL, hbpL, hbtL, hrtL⟩ hml hProg
  have hm0 : ElitistMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs R mem := hm
  have hHdr0 := elitist_view_hdr hm0
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_bwen_grp_start hm0 hVal hg fun _ g0 hg0 => ?_
      refine wp_bwen_grp_end hm0 hVal hg fun _ g1 hg1 => ?_
      refine wp_bwen_grp_kind hm0 hVal hg fun _ kd hkd => ?_
      have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt hgBd.1
      have hg1p : P.g1 gF ≤ P.p := hgBd.2
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same_eb (ts := [f64])
            (fun (effGw, ()) => f64IsFinite effGw = true ∧
              ((P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
                f64ValRat effGw = P.elitistEffWeight gF))
            (fun Jeff hJeff => ?_) (fun _ (effGw, ()) ⟨heffF, heffV⟩ => ?_)
          · sym =>
              fsteps_nogrp
              · tactic =>
                  have hkd0 : kd = 0#32 := by assumption
                  have hbk : P.gKind gF = .bwen := by
                    rw [hkd0] at hkd; unfold decodeBlockKind at hkd
                    exact (Option.some.inj hkd).symm
                  refine ⟨f64IsFinite_zero, fun _ => ?_⟩
                  unfold UnifiedProb.elitistEffWeight; simp [hbk, f64ValRat_zero]
              · ftactic =>
                  have hkdNe0 : kd ≠ 0#32 := by assumption
                  have hbkNe : P.gKind gF ≠ .bwen := fun h => by
                    rw [h] at hkd; unfold decodeBlockKind at hkd
                    cases h1 : kd.toNat with
                    | zero => exact hkdNe0 (BitVec.eq_of_toNat_eq h1)
                    | succ k =>
                      cases k with
                      | zero => simp [h1] at hkd
                      | succ k' => cases k' <;> simp [h1] at hkd
                  refine wp_bwen_grp_weight hm0 hVal hg fun _ gw ⟨hgwF, hgwV⟩ => ?_
                  sym =>
                    fsteps
                    tactic =>
                      refine ⟨hgwF, fun _ => ?_⟩
                      unfold UnifiedProb.elitistEffWeight; simp [hbkNe, hgwV]; rfl
          · peel_blocks
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_same_eb (ts := [f64, i64])
                  (fun (sG, _, ()) =>
                    ∀ (Reg : Tier2BlockRegime P),
                      (P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0) →
                      0 < P.elitistEffWeight gF →
                      (∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true) →
                      (∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ Reg.M_β) →
                      f64IsFinite sG = true ∧ 0 ≤ f64ValRat sG ∧
                      (f64ValRat sG -
                        P.blockL1 gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64))).abs ≤
                        sgDriftBound Reg (P.g1 gF - P.g0 gF) 0)
                  (fun Jsg1 hJsg1 => ?_) (fun _ (sG, _, ()) hsG1 => ?_)
                · sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hBeta := elitist_view_beta hm0
                        clear hHdr0
                        refine wp_loop_inv_same (ts := [f64, i64])
                          (fun (sG1, j, ()) => P.g0 gF ≤ j.toNat ∧ j.toNat ≤ P.g1 gF ∧
                            ∀ (Reg : Tier2BlockRegime P),
                              (∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true) →
                              (∀ c : Fin P.p,
                                (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ Reg.M_β) →
                              f64IsFinite sG1 = true ∧ 0 ≤ f64ValRat sG1 ∧
                              (f64ValRat sG1 - rangeSum (P.g0 gF) j.toNat
                                (fun c : Fin P.p =>
                                  (f64ValRat (sb.betaWs.getD c.val 0#64)).abs)).abs ≤
                                (ratPow (1 + u64) (j.toNat - P.g0 gF) - 1) *
                                  (((j.toNat - P.g0 gF : Nat) : Rat) * Reg.M_β))
                          (fun (_, j, ()) => P.g1 gF - j.toNat)
                          (fun J1 hJ1 => ?_) (fun J1 xs hinv1 ih1 => ?_)
                        · sym =>
                            fsteps
                            tactic =>
                              refine ⟨hg0 ▸ Nat.le_refl _, hg0.symm ▸ hg01, fun Reg _ _ => ?_⟩
                              rw [hg0, Nat.sub_self, ratPow_zero]
                              have h0 : rangeSum (P.g0 gF) (P.g0 gF) (fun c : Fin P.p =>
                                  (f64ValRat (sb.betaWs.getD c.val 0#64)).abs) = 0 := by
                                unfold rangeSum
                                rw [finSum_congr (g := fun _ => (0 : Rat)) (fun c => by
                                  simp [show ¬(P.g0 gF ≤ c.val ∧ c.val < P.g0 gF) by omega]),
                                  finSum_zero]
                              have h0v : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                              rw [h0, h0v]
                              have h00 : ((0 : Rat) - 0).abs = 0 := by
                                rw [show (0 : Rat) - 0 = 0 by grind, rat_abs_of_nn (by decide)]
                              rw [h00]; exact ⟨f64IsFinite_zero, by decide, by grind⟩
                        · rcases xs with ⟨sG1, j, ⟨⟩⟩
                          dsimp only at hinv1
                          rcases hinv1 with ⟨hjGe, hjLe, hS1⟩
                          sym =>
                            fsteps
                            · tactic =>
                                have hjLt : j.toNat < P.g1 gF := hg1 ▸ (by assumption)
                                have h1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                rw [h1]; omega
                            · tactic =>
                                have hjLt : j.toNat < P.g1 gF := hg1 ▸ (by assumption)
                                have h1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                                refine ⟨by rw [h1]; omega, by rw [h1]; omega, fun Reg hβF hβB => ?_⟩
                                have ⟨hf1, hnn1, he1⟩ := hS1 Reg hβF hβB
                                have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
                                have hbG : sb.betaWs[j.toNat]'(by omega) =
                                    sb.betaWs.getD j.toNat 0#64 :=
                                  getElem_eq_getD sb.betaWs 0#64 (by omega) rfl
                                have hst := elitist_loop1_step_pure Reg
                                  (g0 := P.g0 gF) (j := j.toNat) (k := j.toNat - P.g0 gF)
                                  (by omega) hjp (by omega) hβB hf1 hnn1 he1
                                  (hβF ⟨j.toNat, hjp⟩) rfl
                                have hsG1'Rel : floatResultRel .d (UnpackedFloat.add
                                    .binary64 (unpackFloat .d sG1)
                                    (unpackFloat .d ((sb.betaWs.getD j.toNat 0#64) &&&
                                      0x7FFFFFFFFFFFFFFF#64))) r := by
                                  rw [← hbG]; exact (by assumption)
                                have hsG1'Eq :=
                                  floatResultRel_eq_pack_of_res_not_nan hsG1'Rel hst.1
                                rw [h1, hsG1'Eq,
                                  show j.toNat + 1 - P.g0 gF = (j.toNat - P.g0 gF) + 1 by omega]
                                exact hst.2
                            · tactic =>
                                intro Reg _ _ hβF hβB
                                have hjEq : j.toNat = P.g1 gF := by
                                  have hnot : ¬(j.toNat < g1.toNat) := by assumption
                                  dsimp only [gF] at hjLe ⊢; omega
                                rw [hjEq] at hS1
                                have ⟨hf1, hnn1, he1⟩ := hS1 Reg hβF hβB
                                exact ⟨hf1, hnn1, Rat.le_trans he1
                                  (elitist_loop1_to_sgDrift Reg (P.blockSize_le_p gF))⟩
                    · tactic =>
                        intro Reg hkind hpos _ _
                        have hne : fcmpLeaf .gt .d effGw 0#64 = false := by assumption
                        have hgt := (fcmpLeaf_gt_zero_iff heffF).mpr
                          (by rw [heffV hkind]; exact hpos)
                        rw [hgt] at hne; cases hne
                · peel_blocks
                  dsimp only
                  fsplit_wp (elitist_loop2_rate_wp gF hDot hAxpy hVal hbL hrL hcn2L
                    hg0 hg1 hg01 hg1p heffF heffV hsG1 hm0 hQelit)

#assert_std3 bwen_vsolv_update_group_elitist_rate_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistRate
