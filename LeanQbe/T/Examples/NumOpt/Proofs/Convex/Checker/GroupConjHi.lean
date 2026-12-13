/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.GroupConjHi`: FrameCalc WP Proof for `bwen_group_conj_hi` (`<= std3`)

Verifies `bwen_group_conj_hi` against `bwenGroupConjHiSpec` across all 5 Tier-1/Tier-2 cases:
1. `BWEN` or `gw = 0`: sums `bwen_coord_conj_hi_p` via `UnifiedProb.blockConj_bwen`.
2. Pure (or `beta = NULL`) `ELITIST`: `m_hi^2 / (2 * gw)` via `elitist_pure_blockConj`.
3. General `ELITIST`: infimal convolution via `UnifiedProb.blockConj_elitist`.
4. Pure (or `beta = NULL`) `GROUP_SGL`: `sqrt(∑ s_j^2) ≤ gw` via
   `UnifiedProb.blockConj_groupSgl_pure`.
5. General `GROUP_SGL`: beta-direction & zero-beta infimal convolution via
   `UnifiedProb.blockConj_groupSgl_infconv`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Group-Accessor & Group/SGL Helpers -/

private theorem valid_ng_zero {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (h0 : ps.nGroups = 0#64) : P.ng = 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  rw [h0] at hPng; exact hPng.symm

private theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hneN : ps.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
  omega

private theorem valid_grp_g0 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {g : BitVec 64} (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → P.g0 ⟨g.toNat, hg⟩ = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩) := by
  constructor
  · intro h0
    have hP0 := valid_ng_zero hVal h0
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg; simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g0
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by simp [hg0])
    rw [hfin]; exact P.hgPtr0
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
    (hVal : ValidatedProb ps pb P) {g : BitVec 64} (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → P.g1 ⟨g.toNat, hg⟩ = ps.p.toNat) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat + 1 < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩) := by
  have hPp : ps.p.toNat = P.p := hVal.2.1
  constructor
  · intro h0
    have hP0 := valid_ng_zero hVal h0
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg; simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg; omega
    unfold UnifiedProb.g1
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg; simp [hP0, hg0]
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

private theorem valid_grp_kind_w {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {g : BitVec 64} (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 →
      P.gKind ⟨g.toNat, hg⟩ = .bwen ∧ P.gWeight ⟨g.toNat, hg⟩ = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
      decodeBlockKind (pb.gKindWs.getD g.toNat 0#32).toNat = some (P.gKind ⟨g.toNat, hg⟩) ∧
      f64IsFinite (pb.gWws.getD g.toNat 0#64) = true ∧
      f64ValRat (pb.gWws.getD g.toNat 0#64) = P.gWeight ⟨g.toNat, hg⟩) := by
  constructor
  · intro h0
    exact (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (valid_ng_zero hVal h0)).2.2
      ⟨g.toNat, hg⟩
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hLens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg; omega
    have hgk := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).2 ⟨g.toNat, hg⟩
    exact ⟨by omega, by omega, hgk.1, hgk.2.1, hgk.2.2⟩


private theorem groupSgl_pure_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v s : RVec P.p) {sqHi normHi : Rat}
    (hkind : P.gKind g = .groupSgl)
    (hsBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      0 ≤ s j ∧ v j - P.lamPos j ≤ s j ∧ -v j - P.lamNeg j ≤ s j)
    (hsq : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (s j)) ≤ sqHi)
    (hnormNN : 0 ≤ normHi) (hsqLe : sqHi ≤ ratSq normHi) (hnormLe : normHi ≤ P.gWeight g) :
    P.BlockConjBound g v (f64ValRat 0#64) := by
  rw [f64ValRat_zero]
  have hsqGw : ratSq normHi ≤ ratSq (P.gWeight g) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hnormLe hnormNN
    have h2 := Rat.mul_le_mul_of_nonneg_left hnormLe (P.hgWeight g)
    unfold ratSq; grind
  exact P.blockConj_groupSgl_pure g v s hkind hsBd (by grind)

private theorem sq_sum_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {sqHi sj sqj sqHi' : BitVec 64}
    (hPrev : f64IsFinite sqHi = true →
      ∃ s : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          0 ≤ s k ∧ v k - P.lamPos k ≤ s k ∧ -v k - P.lamNeg k ≤ s k) ∧
        rangeSum g0 j (fun k => ratSq (s k)) ≤ f64ValRat sqHi)
    (hsj : 0 ≤ f64ValRat sj ∧ v ⟨j, hj⟩ - P.lamPos ⟨j, hj⟩ ≤ f64ValRat sj ∧
      -v ⟨j, hj⟩ - P.lamNeg ⟨j, hj⟩ ≤ f64ValRat sj)
    (hMul : f64IsFinite sqj = true →
      f64IsFinite sj = true ∧ f64IsFinite sj = true ∧
      f64ValRat sj * f64ValRat sj ≤ f64ValRat sqj)
    (hAdd : f64IsFinite sqHi' = true →
      f64IsFinite sqHi = true ∧ f64IsFinite sqj = true ∧
      f64ValRat sqHi + f64ValRat sqj ≤ f64ValRat sqHi') :
    f64IsFinite sqHi' = true →
      ∃ s' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          0 ≤ s' k ∧ v k - P.lamPos k ≤ s' k ∧ -v k - P.lamNeg k ≤ s' k) ∧
        rangeSum g0 (j + 1) (fun k => ratSq (s' k)) ≤ f64ValRat sqHi' := by
  intro hf'
  obtain ⟨hfS, hfq, haddLe⟩ := hAdd hf'
  obtain ⟨_, _, hmulLe⟩ := hMul hfq
  obtain ⟨s, hs, hsum⟩ := hPrev hfS
  let s' : RVec P.p := fun k => if k.val = j then f64ValRat sj else s k
  refine ⟨s', ?_, ?_⟩
  · intro k hk1 hk2
    dsimp only [s']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hsj
    · simp only [hkj, ↓reduceIte]; exact hs k hk1 (by omega)
  · have hEq : (fun k : Fin P.p => ratSq (s' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat sj) else ratSq (s k) := by
      funext k; dsimp only [s']; split <;> rfl
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (s k)) (ratSq (f64ValRat sj))]
    change ratSq (f64ValRat sj) ≤ f64ValRat sqj at hmulLe
    grind

private theorem fused_sgl_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {usq uj usqj usq' h2 cj h2' : BitVec 64}
    (hPrev : f64IsFinite usq = true → f64IsFinite h2 = true →
      ∃ u c : RVec P.p,
        rangeSum g0 j (fun k => ratSq (u k)) ≤ f64ValRat usq ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat h2)
    (hMul : f64IsFinite usqj = true →
      f64IsFinite uj = true ∧ f64IsFinite uj = true ∧
      f64ValRat uj * f64ValRat uj ≤ f64ValRat usqj)
    (hAddU : f64IsFinite usq' = true →
      f64IsFinite usq = true ∧ f64IsFinite usqj = true ∧
      f64ValRat usq + f64ValRat usqj ≤ f64ValRat usq')
    (hCj : f64IsFinite cj = true →
      ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
        (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAddH : f64IsFinite h2' = true →
      f64IsFinite h2 = true ∧ f64IsFinite cj = true ∧
      f64ValRat h2 + f64ValRat cj ≤ f64ValRat h2') :
    f64IsFinite usq' = true → f64IsFinite h2' = true →
      ∃ u' c' : RVec P.p,
        rangeSum g0 (j + 1) (fun k => ratSq (u' k)) ≤ f64ValRat usq' ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat h2' := by
  intro hfu' hfh'
  obtain ⟨hfu, hfq, haddU⟩ := hAddU hfu'
  obtain ⟨_, _, hmulU⟩ := hMul hfq
  obtain ⟨hfh, hfcj, haddH⟩ := hAddH hfh'
  obtain ⟨u, c, husq, hc, hsum⟩ := hPrev hfu hfh
  let u' : RVec P.p := fun k => if k.val = j then f64ValRat uj else u k
  let c' : RVec P.p := fun k => if k.val = j then f64ValRat cj else c k
  refine ⟨u', c', ?_, ?_, ?_⟩
  · have hEq : (fun k : Fin P.p => ratSq (u' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat uj) else ratSq (u k) := by
      funext k; dsimp only [u']; split <;> rfl
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (u k)) (ratSq (f64ValRat uj))]
    change ratSq (f64ValRat uj) ≤ f64ValRat usqj at hmulU
    grind
  · intro k hk1 hk2 z hlo hhi
    dsimp only [u', c']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj hfcj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]; exact hc k hk1 (by omega) z hlo hhi
  · dsimp only [c']; rw [rangeSum_update hg0 hj c (f64ValRat cj)]; grind

private def GrpPosRest (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
  array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ R

private theorem grpFlat_split_grp_pos {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hne : ps.nGroups ≠ 0#64) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      GrpPosRest ps pb ((if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  have hm := mem_of_grpFlat hf
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold GrpPosRest
  simp only [hne, ↓reduceIte] at hm
  exact sep_cast hm (by ac_rfl)


private theorem grp_is_pure_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    {probPtr betaPtr thetaPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, g0, g1, ()))
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hk : ∀ (ok : Bool), wp Γ Q X (k (ok, ())) m) :
    wp Γ Q X (Expr.call "bwen_group_is_pure" args k) m := by
  have hm := mem_of_grpFlat hf
  refine head_wp_call hargs ?_
  exact hPure _ m _ X ⟨ps, pb, P,
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R,
    sep_cast hm (by ac_rfl), hVal, hg01, hg1p, fun ok _ => hk ok⟩

/-! ## 2. Case 4 & Case 5 Sub-ASTs and Modular WP Proofs -/

private abbrev GrpQFlat (Q : Post [f64]) (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
    OutPres out0 outL →
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
    (f64IsFinite r = true →
      P.BlockConjBound gF (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
        (f64ValRat r)) →
    Q (r, ()) ml

private abbrev GrpPInf (Q : Post [f64]) (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Prop :=
  ∀ (outL : BwenCertOutStruct) (ml : Mem 64),
    OutPres out0 outL →
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
    Q (ivPInfBits, ()) ml

private c0_subexpr! bwenGroupConjAfterHeaderSub from bwen_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr_slice! headerSlice from bwen_group_conj_hi_body at [] cut
  [kAfter at [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]]

private c0_subexpr_slice! dispatchSlice from bwenGroupConjAfterHeaderSub at [] cut
  [kCase1 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
              to_group, body 0],
   kCase23 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
               to_call "bwen_group_is_pure", callSkip, to_jnz, jnzT],
   kCase4 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
              to_call "bwen_group_is_pure", callSkip, to_jnz, jnzF, to_group, body 0],
   kCase5 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
              to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
              to_call "bwen_group_is_pure", callSkip, to_jnz, jnzF,
              to_group, entry, to_jnz, jnzF, to_jnz, jnzF]]

private c0_subexpr! case5Loop12Sub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! case5aSglSub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! case5bSglSub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private c0_subexpr! case5bFusedSub from case5bSglSub at
  [to_group, body 0, to_jnz, jnzF, to_call "f64_sqrt_hi", callSkip,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

private theorem case4_pure_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hVal : ValidatedProb ps pb P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (case4PureSglSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi) mem := by
  unfold case4PureSglSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg01 : g0.toNat ≤ g1.toNat := (by omega); have hg1p : g1.toNat ≤ P.p := by omega
  have hFlatUnf0 := hf0; unfold GrpFlat at hFlatUnf0
  refine wp_loop_inv (ts := [f64, i64])
    (fun (sqHi, j, ()) ml =>
      g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr
          ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite sqHi = true →
          ∃ s : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
              0 ≤ s k ∧ P.xtVec θ k - P.lamPos k ≤ s k ∧
              -P.xtVec θ k - P.lamNeg k ≤ s k) ∧
            rangeSum g0.toNat j.toNat (fun k => ratSq (s k)) ≤
              f64ValRat sqHi))
    (fun (_, j, ()) _ => g1.toNat - j.toNat)
    (fun J4 hJ4 => ?_) (fun J4 (sqHi, j, ()) ml hinv4 ih4 => ?_)
  · sym =>
      fsteps_nogrp
      tactic =>
        refine ⟨Nat.le_refl _, hg01, out0, hPres0, hf0, fun _ =>
          ⟨fun _ => 0, fun _ h1 h2 => by omega, ?_⟩⟩
        rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
  rcases hinv4 with ⟨hjGe, hjLe, outL, hPresL, hfL, hSqInv⟩
  have hU := hfL; unfold GrpFlat at hU
  clear hf0 hFlatUnf0
  sym =>
    fsteps_nogrp
    · fstep; fsteps_nogrp
      ftactic =>
        have hJpinf : ∀ outP mP, OutPres out0 outP →
            GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
              outP R mP → J () mP := fun outP mP hP hfP => by
          apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
        clear hJ
        have hjLt : j.toNat < g1.toNat := by assumption
        have hjp : j.toNat < P.p := by omega
        refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp
          hthetaL fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
        cases ok0
        · sym => fsteps_nogrp; tactic => exact hJpinf out0' m0' hPres0' hf0'
        obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
        sym =>
          fsteps_nogrp
          ftactic => {
        refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0'
          hNormCtx hS hX fun ok out1 m1 hPres1 hf1 hok => ?_
        have hU1 := hf1; unfold GrpFlat at hU1
        clear hfL hU
        cases ok
        · sym => fsteps_nogrp; tactic => exact hJpinf out1 m1 hPres1 hf1
        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
        sym =>
          fsteps_nogrp; fcall hSubHi; rename_i sp hsp
          fsteps_nogrp; fcall hSubHi; rename_i sn hsn
          fsteps_nogrp
          fjoin0_same
          · fsteps_nogrp; tactic => exact hPinf out1 m1 hPres1 hf1
          fsteps_nogrp
          ftactic =>
            have hspF : f64IsFinite sp = true := (f64IsFinite_iff_expMask sp).mpr (by assumption)
            have hsnF : f64IsFinite sn = true := (f64IsFinite_iff_expMask sn).mpr (by assumption)
            fjoin_same (fun (mx1 : BitVec 64) => IvMaxSpec sp sn mx1)
            rotate_left
            · set_option framecalc.normIdx false in
              sym =>
                fsteps
                · tactic =>
                    exact absurd (by assumption) (not_abs_gt_expMask_of_finite hspF)
                · tactic =>
                    exact absurd (by assumption) (not_abs_gt_expMask_of_finite hsnF)
                · tactic =>
                    exact ⟨hspF, Rat.le_refl, Rat.le_of_lt
                      ((fcmpLeaf_eq_rat_gt hspF hsnF).mp (by assumption))⟩
                · tactic =>
                    exact ⟨hsnF, f64_le_of_not_gt hspF hsnF (by assumption),
                      Rat.le_refl⟩
            rename_i hmx1
            sym =>
              fsteps_nogrp
              ftactic =>
                fjoin_same (fun (sj : BitVec 64) => IvMaxSpec 0#64 mx1 sj)
                rotate_left
                · set_option framecalc.normIdx false in
                  sym =>
                    fsteps
                    · tactic =>
                        exact absurd (by assumption) (not_abs_gt_expMask_of_finite hmx1.1)
                    · tactic =>
                        exact ⟨f64IsFinite_zero, Rat.le_refl, Rat.le_of_lt
                          ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp
                            (by assumption))⟩
                    · tactic =>
                        exact ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero
                          hmx1.1 (by assumption), Rat.le_refl⟩
                rename_i hsj
                sym =>
                  fsteps_nogrp; fcall hMulHi; rename_i sqj hSqj
                  fsteps_nogrp; fcall hAddHi; rename_i sqHi' hAdd
                  fsteps_nogrp
                  · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
                  · tactic =>
                      have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                      have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjp⟩
                      have hspLe := (hsp hspF).2.2
                      have hsnLe := (hsn hsnF).2.2
                      have h0Le : (0 : Rat) ≤ f64ValRat sj := by
                        simpa [f64ValRat_zero] using hsj.2.1
                      rw [getElem_eq_getD pb.lpWs 0#64 (by omega) rfl,
                        hCj.2.1] at hspLe
                      rw [getElem_eq_getD pb.lnWs 0#64 (by omega) rfl,
                        hCj.2.2.2.1, f64ValRat_neg] at hsnLe
                      refine ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                        out1, hPres1, hf1, ?_⟩
                      rw [hj1]
                      have := hmx1.2.1; have := hmx1.2.2; have := hsj.2.2
                      dsimp only [θ] at hloLe hhiGe ⊢
                      exact sq_sum_step hjGe hjp hSqInv
                        ⟨h0Le, by grind, by grind⟩ hSqj hAdd
          }
    · -- Loop 4 exit (`j = g1`)
      fsteps_nogrp; fcall hSqrtHi; rename_i normHi hNorm
      fsteps_nogrp
      fjoin0_same
      · fsteps_nogrp; tactic => exact hPinf outL _ hPresL hfL
      fsteps_nogrp
      tactic =>
        have hjEq : j.toNat = g1.toNat := by omega
        refine hQflat 0#64 outL _ hPresL hfL fun _ => ?_
        have hnF : f64IsFinite normHi = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
        have hnLe : f64ValRat normHi ≤ f64ValRat gw :=
          (fcmpLeaf_eq_rat_le hnF hgwF).mp (by assumption)
        obtain ⟨hsqF, _, hnNN, hsqLe⟩ := hNorm hnF
        obtain ⟨s, hs, hsum⟩ := hSqInv hsqF
        rw [hg0Eq, hjEq, hg1Eq] at hsum
        rw [hgwV] at hnLe
        exact groupSgl_pure_blockConj P gF (P.xtVec θ) s hKindSgl
          (fun k hk1 hk2 => hs k (by omega) (by omega)) hsum hnNN hsqLe hnLe

private theorem case5_loop12_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 etaN inv1mcHi ctHi scaleJ : BitVec 64}
    {useBetaDir : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mJ : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hJ5 : Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
      betaWs thetaWs out0 R useBetaDir scaleJ mJ)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X
      (case5Loop12Sub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 etaN inv1mcHi ctHi
        useBetaDir scaleJ) mJ := by
  unfold case5Loop12Sub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := (by omega); have hg1p : g1.toNat ≤ P.p := by omega
  rcases hJ5 with ⟨outJ, u, hPresJ, hfJ, huNorm, huFalse, huTrue⟩
  refine wp_loop_inv (ts := [i64, f64])
    (fun (jF, h2Hi, ()) ml =>
      g0.toNat ≤ jF.toNat ∧ jF.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr
          ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite h2Hi = true →
          ∃ c : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jF.toNat →
              ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat jF.toNat c ≤ f64ValRat h2Hi))
    (fun (jF, _, ()) _ => g1.toNat - jF.toNat)
    (fun J12 hJ12 => ?_)
    (fun J12 (jF, h2Hi, ()) ml hinv12 ih12 => ?_)
  · sym =>
      fsteps_nogrp
      tactic =>
        refine ⟨Nat.le_refl _, hg01, outJ, hPresJ, hfJ, fun _ =>
          ⟨fun _ => 0, fun _ h1 h2 => by omega, ?_⟩⟩
        rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
  rcases hinv12 with ⟨hjGe, hjLe, outL, hPresL, hfL, hH2Inv⟩
  have hU := hfL; unfold GrpFlat at hU; simp only [hbetaNe, ↓reduceIte] at hU
  clear hfJ
  sym =>
    fsteps_nogrp
    · fstep; fsteps_nogrp
      ftactic =>
        have hJpinf : ∀ outP mP, OutPres out0 outP →
            GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs
              thetaWs outP R mP → J () mP := fun outP mP hP hfP => by
          apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
        clear hJ
        have hjLt : jF.toNat < g1.toNat := by assumption
        have hjp : jF.toNat < P.p := by omega
        refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal
          hjp hthetaL fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
        cases ok0
        · sym => fsteps_nogrp; tactic => exact hJpinf out0' m0' hPres0' hf0'
        obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
        sym =>
          fsteps_nogrp
          ftactic => {
        refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0'
          hNormCtx hS hX fun ok out1 m1 hPres1 hf1 hok => ?_
        have hU1 := hf1; unfold GrpFlat at hU1; simp only [hbetaNe, ↓reduceIte] at hU1
        clear hfL hU
        cases ok
        · sym => fsteps_nogrp; tactic => exact hJpinf out1 m1 hPres1 hf1
        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            fjoin_same (fun (uj : BitVec 64) =>
              f64IsFinite uj = true →
                f64ValRat uj = u ⟨jF.toNat, hjp⟩)
            rotate_left
            · sym =>
                fsteps_nogrp
                · tactic =>
                    intro hujF
                    have hRel : floatResultRel .d
                        (UnpackedFloat.mul .binary64
                          (unpackFloat .d scaleJ)
                          (unpackFloat .d
                            (betaWs[jF.toNat]'(by omega))))
                        r := by assumption
                    rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]
                      at hRel
                    exact huTrue (by assumption) ⟨jF.toNat, hjp⟩
                      (by dsimp only; omega) (by dsimp only; omega)
                      r hRel hujF
                · tactic =>
                    intro _
                    rw [f64ValRat_zero',
                      huFalse (by assumption) ⟨jF.toNat, hjp⟩
                        (by dsimp only; omega)
                        (by dsimp only; omega)]
            rename_i hujEq
            sym =>
              fsteps_nogrp; fcall hSubLo; rename_i wLo hwLo
              fsteps_nogrp; fcall hSubHi; rename_i wHi hwHi
              fsteps_nogrp
              ftactic =>
                refine coord_conj_grp_wp hCoord rfl hf1 hVal hjp
                  fun cj hcj => ?_
                sym =>
                  fsteps_nogrp
                  · fcall hAddHi; rename_i h2Hi' hAdd
                    fsteps_nogrp
                    · tactic => rw [bv64_add1_toNat jF (by unfold bwenMaxDim at hpM; omega)]; omega
                    · tactic =>
                        have hj1 := bv64_add1_toNat jF (by unfold bwenMaxDim at hpM; omega)
                        have hcjF := (f64IsFinite_iff_expMask cj).mpr (by assumption)
                        obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
                        obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
                        obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
                        have huE := hujEq hujF
                        refine ⟨by rw [hj1]; omega,
                          by rw [hj1]; omega, out1, hPres1, hf1, ?_⟩
                        rw [hj1]
                        exact coord_sum_step (v := fun k =>
                            P.xtVec θ k - u k)
                          hjGe hjp hH2Inv (fun z hlo hhi =>
                            hcjBd (P.xtVec θ ⟨jF.toNat, hjp⟩ -
                              u ⟨jF.toNat, hjp⟩) z
                              (huE ▸ rat_sub_bracket_lo hwLoLe hloLe)
                              (huE ▸ rat_sub_bracket_hi hwHiGe hhiGe)
                              hlo hhi)
                          hAdd
                  · tactic => exact hPinf out1 m1 hPres1 hf1
          }
    · tactic =>
        have hjEq : jF.toNat = g1.toNat := by omega
        refine hQflat h2Hi outL _ hPresL hfL fun hfH => ?_
        obtain ⟨c, hc, hsum⟩ := hH2Inv hfH
        rw [hg0Eq, hjEq, hg1Eq] at hsum
        exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c
          hKindSgl huNorm
          (fun k hk1 hk2 => hc k (by omega) (by omega)) hsum

private theorem case5a_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw bnorm2 j0 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hT : fcmpLeaf .gt .d bnorm2 0#64 = true)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ) :
    wp Γ Q X (case5aSglSub betaPtr g0 g1 gw bnorm2 j0 (J5, ())) mem := by
  unfold case5aSglSub
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := (by omega); have hg1p : g1.toNat ≤ P.p := by omega
  have hU50 := hf0; unfold GrpFlat at hU50; simp only [hbetaNe, ↓reduceIte] at hU50
  sym =>
    fsteps_nogrp
    fjoin_same
    · -- After `scale = (bnorm > 0) ? (gw / bnorm) : 0.0`
      fsteps_nogrp
      -- Break join for `while (tries < 6u)`
      fjoin_same
      · -- After `while (tries < 6u)`: Loop 5a.3 (`usq_chk`)
        fsteps_nogrp
        ftactic =>
          rename_i jB scaleB triesB
          refine wp_loop_inv_same (ts := [i64, f64])
            (fun (jC, usqChk, ()) =>
              g0.toNat ≤ jC.toNat ∧ jC.toNat ≤ g1.toNat ∧
              (f64IsFinite usqChk = true →
                rangeSum g0.toNat jC.toNat (fun k : Fin P.p =>
                  ratSq (f64ValRat
                    (f64Mul scaleB (betaWs.getD k.val 0#64)))) ≤
                  f64ValRat usqChk))
            (fun (jC, _, ()) => g1.toNat - jC.toNat)
            (fun Jc hJc => ?_)
            (fun Jc (jC, usqChk, ()) hinvC ihC => ?_)
          · sym =>
              fsteps_nogrp
              tactic =>
                refine ⟨Nat.le_refl _, hg01, fun _ => ?_⟩
                rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
          rcases hinvC with ⟨hjGe, hjLe, hUsqInv⟩
          sym =>
            fsteps_nogrp
            · fcall hMulHi; rename_i usqj hMul
              fsteps_nogrp; fcall hAddHi; rename_i usqChk' hAdd
              fsteps_nogrp
              · tactic => rw [bv64_add1_toNat jC (by unfold bwenMaxDim at hpM; omega)]; omega
              · tactic =>
                  have hjLt : jC.toNat < g1.toNat := by assumption
                  have hjp : jC.toNat < P.p := by omega
                  have hj1 := bv64_add1_toNat jC (by unfold bwenMaxDim at hpM; omega)
                  have hRel : floatResultRel .d
                      (UnpackedFloat.mul .binary64
                        (unpackFloat .d scaleB)
                        (unpackFloat .d
                          (betaWs[jC.toNat]'(by omega))))
                      r := by assumption
                  rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]
                    at hRel
                  refine ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                    ?_⟩
                  rw [hj1]
                  exact beta_dir_usq_step hjGe hjp hUsqInv hRel
                    hMul hAdd
            · -- Exit Loop 5a.3 (`jC = g1`): `unorm_chk`
              fcall hSqrtHi; rename_i unormChk hSqrt
              fsteps_nogrp
              fjoin_same (fun (scaleOut : BitVec 64) =>
                Case5JoinInv probPtr betaPtr thetaPtr outPtr
                  ps pb P gF betaWs thetaWs out0 R true scaleOut
                  mem)
              · fsteps_nogrp
                tactic =>
                  have hT : fcmpLeaf .gt .d bnorm2 0#64 = true :=
                    by assumption
                  rw [hT]; exact by assumption
              · fsteps
                · tactic =>
                    have hjEq : jC.toNat = g1.toNat := by omega
                    have hunF := (f64IsFinite_iff_expMask unormChk).mpr (by assumption)
                    have hunLe :
                        f64ValRat unormChk ≤ P.gWeight gF := by
                      rw [← hgwV]
                      exact (fcmpLeaf_eq_rat_le hunF hgwF).mp
                        (by assumption)
                    rw [hg0Eq, hjEq, hg1Eq] at hUsqInv
                    exact case5_join_beta_ok hPres0 hf0 hUsqInv
                      hSqrt hunF hunLe
                · tactic => exact case5_join_zero true hPres0 hf0
                · tactic => exact case5_join_zero true hPres0 hf0
      · -- `while (tries < 6u)` heuristic refinement loop
        ftactic =>
          refine wp_loop_inv_same (ts := [i64, f64, i32])
            (fun (_, _, tries, ()) => tries.toNat ≤ 6)
            (fun (_, _, tries, ()) => 6 - tries.toNat)
            (fun Jtr hJtr => ?_)
            (fun Jtr (jT, scaleT, tries, ()) htrLe ihtr => ?_)
          · sym => fsteps_nogrp; tactic => decide
          sym =>
            fsteps_nogrp
            · -- `tries < 6u`: inner `while (j < g1)` (`usq_hi`)
              ftactic =>
                refine wp_loop_inv_same (ts := [i64, f64])
                  (fun (jI, _, ()) => jI.toNat ≤ g1.toNat)
                  (fun (jI, _, ()) => g1.toNat - jI.toNat)
                  (fun Ji hJi => ?_)
                  (fun Ji (jI, usqI, ()) hjILe ihI => ?_)
                · sym => fsteps_nogrp; tactic => exact hg01
                sym =>
                  fsteps_nogrp
                  · fcall hMulHi
                    fsteps_nogrp; fcall hAddHi
                    fsteps_nogrp
                    · tactic => rw [bv64_add1_toNat jI (by unfold bwenMaxDim at hpM; omega)]; omega
                    · tactic => rw [bv64_add1_toNat jI (by unfold bwenMaxDim at hpM; omega)]; omega
                  · fcall hSqrtHi
                    fsteps_nogrp
                    fjoin0_same
                    · fsteps_nogrp
                      fcall hDivLo
                      fsteps_nogrp; fcall hMulLo
                      fsteps_nogrp; fcall hDn
                      fsteps_nogrp
                      · tactic =>
                          have htLt : tries.toNat < 6 := by assumption
                          have ht1 : (tries + 1).toNat = tries.toNat + 1 := by bv_omega
                          rw [ht1]; omega
                      · tactic =>
                          have htLt : tries.toNat < 6 := by assumption
                          have ht1 : (tries + 1).toNat = tries.toNat + 1 := by bv_omega
                          rw [ht1]; omega
                    · fsteps_nogrp
    · fsteps

private theorem case5b_fused_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi scaleS : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5b : Cont [i64, f64]} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPresL : OutPres out0 outL)
    (hfL : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hJ5b : ∀ (xs : Tup Val [i64, f64]) (mOut : Mem 64),
      Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R false xs.2.1 mOut →
      J5b xs mOut) :
    wp Γ Q X
      (case5bFusedSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi (J5b, ()) scaleS)
      ml := by
  unfold case5bFusedSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg01 : g0.toNat ≤ g1.toNat := (by omega); have hg1p : g1.toNat ≤ P.p := by omega
  have hU := hfL; unfold GrpFlat at hU
  refine wp_loop_inv (ts := [i64, f64, f64])
    (fun (jT, usqT, h2T, ()) ml2 =>
      g0.toNat ≤ jT.toNat ∧ jT.toNat ≤ g1.toNat ∧
      ∃ out2, OutPres out0 out2 ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr
          ps pb betaWs thetaWs out2 R ml2 ∧
        (f64IsFinite usqT = true →
          f64IsFinite h2T = true →
          ∃ u c : RVec P.p,
            rangeSum g0.toNat jT.toNat
              (fun k => ratSq (u k)) ≤
              f64ValRat usqT ∧
            (∀ k : Fin P.p,
              g0.toNat ≤ k.val → k.val < jT.toNat →
              ∀ z, loSat (P.lo k) z →
                hiSat (P.hi k) z →
                (P.xtVec θ k - u k) * z ≤
                  P.penCoord k z + c k) ∧
            rangeSum g0.toNat jT.toNat c ≤
              f64ValRat h2T))
    (fun (jT, _, _, ()) _ => g1.toNat - jT.toNat)
    (fun Jt hJt => ?_)
    (fun Jt (jT, usqT, h2T, ()) ml2 hinvT ihT => ?_)
  · sym =>
      fsteps_nogrp
      tactic =>
        refine ⟨Nat.le_refl _, hg01, outL, hPresL,
          hfL, fun _ _ =>
            ⟨fun _ => 0, fun _ => 0, ?_,
              fun _ h1 h2 => by omega, ?_⟩⟩
        · rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
        · rw [rangeSum_empty, f64ValRat_zero']; exact Rat.le_refl
  rcases hinvT with
    ⟨hjGe, hjLe, out2, hPres2, hf2, hFusedInv⟩
  have hU2 := hf2; unfold GrpFlat at hU2; simp only [hbetaNe, ↓reduceIte] at hU2
  clear hfL hU
  sym =>
    fsteps_nogrp
    · fstep; fsteps_nogrp
      ftactic =>
        have hJpinf : ∀ outP mP, OutPres out0 outP →
            GrpFlat probPtr betaPtr thetaPtr outPtr
              ps pb betaWs thetaWs outP R mP →
            J () mP := fun outP mP hP hfP => by
          apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
        clear hJ
        have hjLt : jT.toNat < g1.toNat := by assumption
        have hjp : jT.toNat < P.p := by omega
        refine iv_dot_and_norm_grp_wp hDotNorm rfl
          hPres2 hf2 hVal hjp hthetaL
          fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
        cases ok0
        · sym => fsteps_nogrp; tactic => exact hJpinf out0' m0' hPres0' hf0'
        obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
        sym =>
          fsteps_nogrp
          ftactic => {
        refine iv_norm_enclose_grp_wp hEncPair
          hjp rfl hPres0' hf0' hNormCtx hS hX
          fun ok out3 m3 hPres3 hf3 hok => ?_
        have hU3 := hf3; unfold GrpFlat at hU3; simp only [hbetaNe, ↓reduceIte] at hU3
        clear hf2 hU2
        cases ok
        · sym => fsteps_nogrp; tactic => exact hJpinf out3 m3 hPres3 hf3
        obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
        sym =>
          fsteps_nogrp
          fjoin_same
          · fsteps_nogrp
            fcall hMulHi; rename_i usqj hMulU
            fsteps_nogrp; fcall hAddHi; rename_i usqT' hAddU
            fsteps_nogrp; fcall hSubLo; rename_i wLo hwLo
            fsteps_nogrp; fcall hSubHi; rename_i wHi hwHi
            fsteps_nogrp
            ftactic =>
              refine coord_conj_grp_wp hCoord rfl
                hf3 hVal hjp fun cj hcj => ?_
              sym =>
                fsteps_nogrp; fcall hAddHi; rename_i h2T' hAddH
                fsteps_nogrp
                · tactic => rw [bv64_add1_toNat jT (by unfold bwenMaxDim at hpM; omega)]; omega
                · tactic =>
                    have hj1 := bv64_add1_toNat jT (by unfold bwenMaxDim at hpM; omega)
                    refine ⟨by rw [hj1]; omega,
                      by rw [hj1]; omega,
                      out3, hPres3, hf3, ?_⟩
                    rw [hj1]
                    exact fused_sgl_step hjGe hjp
                      hFusedInv hMulU hAddU
                      (fun hcjF z hlo hhi => by
                        obtain ⟨hwLoF, hwHiF,
                            hcjBd⟩ := hcj hcjF
                        obtain ⟨_, _, hwLoLe⟩ := hwLo hwLoF
                        obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
                        exact hcjBd _ z
                          (rat_sub_bracket_lo
                            hwLoLe hloLe)
                          (rat_sub_bracket_hi
                            hwHiGe hhiGe)
                          hlo hhi) hAddH
          · fsteps
          }
    · -- Exit Loop 5b.2 (`jT = g1`): `unorm_chk`
      fcall hSqrtHi; rename_i unormChk hSqrt
      fsteps_nogrp
      · -- `iv_is_finite(unorm_chk) && <= gw`
        fsteps
        · tactic =>
            have hjEq : jT.toNat = g1.toNat := by omega
            refine hQflat h2T out2 _ hPres2 hf2
              fun hh2F => ?_
            have hunF := (f64IsFinite_iff_expMask unormChk).mpr (by assumption)
            have hunLe :
                f64ValRat unormChk ≤ P.gWeight gF :=
              by
                rw [← hgwV]
                exact (fcmpLeaf_eq_rat_le hunF
                  hgwF).mp (by assumption)
            obtain ⟨husqF, _, hunNN, husqLe⟩ := hSqrt hunF
            obtain ⟨u, c, husq, hc, hsum⟩ := hFusedInv husqF hh2F
            rw [hg0Eq, hjEq, hg1Eq] at husq hsum
            have hsqGw := ratSq_le_of_le_nonneg hunNN hunLe
            exact groupSgl_infconv_blockConj P gF
              (P.xtVec θ) u c hKindSgl
              (Rat.le_trans husq
                (Rat.le_trans husqLe hsqGw))
              (fun k hk1 hk2 =>
                hc k (by omega) (by omega)) hsum
        · tactic => exact hPinf out2 _ hPres2 hf2
      · tactic => exact case5_join_zero false hPres2 hf2
      · tactic => exact case5_join_zero false hPres2 hf2

private theorem case5b_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi bnorm2 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hF : fcmpLeaf .gt .d bnorm2 0#64 = false)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ) :
    wp Γ Q X
      (case5bSglSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi (J5, ())) mem := by
  unfold case5bSglSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg01 : g0.toNat ≤ g1.toNat := (by omega); have hg1p : g1.toNat ≤ P.p := by omega
  have hFlatUnf0 := hf0; unfold GrpFlat at hFlatUnf0
  have hU50 := hf0; unfold GrpFlat at hU50; simp only [hbetaNe, ↓reduceIte] at hU50
  refine wp_loop_inv (ts := [i64, f64])
    (fun (jS, _, ()) ml => jS.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr
          ps pb betaWs thetaWs outL R ml)
    (fun (jS, _, ()) _ => g1.toNat - jS.toNat)
    (fun Js hJs => ?_)
    (fun Js (jS, smSq, ()) ml hinvS ihS => ?_)
  · sym => fsteps_nogrp; tactic => exact ⟨hg01, out0, hPres0, hf0⟩
  rcases hinvS with ⟨hjSLe, outL, hPresL, hfL⟩
  have hU := hfL; unfold GrpFlat at hU; simp only [hbetaNe, ↓reduceIte] at hU
  clear hf0 hFlatUnf0 hU50
  sym =>
    fsteps_nogrp
    · fstep; fsteps_nogrp
      ftactic =>
        have hJpinf : ∀ outP mP, OutPres out0 outP →
                GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outP R mP →
                J () mP := fun outP mP hP hfP => by
                apply hJ () mP; sym => (fsteps_nogrp; tactic => exact hPinf outP mP hP hfP)
        clear hJ
        have hjLt : jS.toNat < g1.toNat := by assumption
        have hjp : jS.toNat < P.p := by omega
        refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL
          hVal hjp hthetaL fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
        cases ok0
        · sym => fsteps_nogrp; tactic => exact hJpinf out0' m0' hPres0' hf0'
        obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
        sym =>
          fsteps_nogrp
          ftactic => {
        refine iv_norm_enclose_grp_wp hEncPair hjp rfl
          hPres0' hf0' hNormCtx hS hX
          fun ok out1 m1 hPres1 hf1 _ => ?_
        have hU1 := hf1; unfold GrpFlat at hU1; simp only [hbetaNe, ↓reduceIte] at hU1
        clear hfL hU
        cases ok
        · sym => fsteps_nogrp; tactic => exact hJpinf out1 m1 hPres1 hf1
        sym =>
          fsteps_nogrp
          fjoin_same
          · fsteps_nogrp
            fcall hMulHi
            fsteps_nogrp; fcall hAddHi
            fsteps_nogrp
            · tactic => rw [bv64_add1_toNat jS (by unfold bwenMaxDim at hpM; omega)]; omega
            · tactic =>
                have hj1 := bv64_add1_toNat jS (by unfold bwenMaxDim at hpM; omega)
                exact ⟨by rw [hj1]; omega, out1, hPres1, hf1⟩
          · fsteps
          }
    · -- Exit Loop 5b.1: `sm_norm = f64_sqrt_hi(sm_sq)`
      fcall hSqrtHi
      fsteps_nogrp
      -- Join after `if (iv_is_finite(sm_norm) && sm_norm > 0)`
      fjoin (fun (_, scaleOut, _) mOut =>
        Case5JoinInv probPtr betaPtr thetaPtr outPtr
          ps pb P gF betaWs thetaWs out0 R false scaleOut mOut)
      · fsteps_nogrp
        tactic => rw [hF]; exact by assumption
      · fsteps_nogrp
        · -- `iv_is_finite(sm_norm) && sm_norm > 0.0`
          fjoin_same
          · -- After `scale = ...`: Fused Loop 5b.2
            ftactic =>
              fsplit_wp (case5b_fused_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hDotNorm hEncPair
                hCoord hVal hbetaNe hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV hNormCtx hPresL hfL
                hQflat hPinf)
              assumption
          · fsteps_nogrp
            fcall hDivLo
            fsteps_nogrp; fcall hDn
            fsteps
        · tactic => exact case5_join_zero false hPresL hfL
        · tactic => exact case5_join_zero false hPresL hfL

private theorem case5_gen_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X
      (case5GenSglSub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi) mem := by
  unfold case5GenSglSub
  have hpM := P.hp.2; have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := (by omega); have hg1p : g1.toNat ≤ P.p := by omega
  -- Loop 5.0: heuristic `bnorm2 += beta[j] * beta[j]`
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (_, j, ()) => j.toNat ≤ g1.toNat)
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J50 hJ50 => ?_) (fun J50 (bnorm2, j, ()) hj50Le ih50 => ?_)
  · sym => fsteps_nogrp; tactic => exact hg01
  have hU50 := hf0; unfold GrpFlat at hU50; simp only [hbetaNe, ↓reduceIte] at hU50
  sym =>
    fsteps_nogrp
    · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
    · tactic => rw [bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)]; omega
    -- Exit Loop 5.0: `use_beta_dir = (bnorm2 > 0.0)`, join before Loop 12
    ftactic =>
      fjoin (fun (jJ, scaleJ, _) mJ =>
        Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
          betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) scaleJ mJ)
      · rename_i mJ hJ5
        fsplit_wp (case5_loop12_wp hAddHi hSubLo hSubHi hDotNorm hEncPair hCoord hVal
          hbetaNe hbetaLen hthetaL hg0Eq hg1Eq hKindSgl hNormCtx hJ5 hQflat hPinf)
      · sym =>
          fstep
          · ftactic =>
              fsplit_wp (case5a_sgl_wp (bnorm2 := bnorm2) hDn hAddHi hMulLo hMulHi
                hDivLo hSqrtHi hbetaNe hbetaLen hg0Eq hg1Eq hgwF hgwV (by assumption) hPres0 hf0)
              · assumption
              · assumption
          · ftactic =>
              fsplit_wp (case5b_sgl_wp hDn hAddHi hSubLo hSubHi hMulHi hDivLo hSqrtHi
                hDotNorm hEncPair hCoord hVal hbetaNe hbetaLen hthetaL hg0Eq hg1Eq
                hKindSgl hgwF hgwV (by assumption) hNormCtx hPres0 hf0 hQflat hPinf)
              · assumption
              · assumption

/-! ## 3. FrameCalc WP Proof for `bwen_group_conj_hi` -/

private theorem bwen_group_conj_dispatch_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr tauHi g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    {kCase1 : Val f64 → Val f64 → Val f64 → Expr Val Cont [f64]}
    {kCase23 : Val f64 → Val f64 → Val f64 → Val .bool → Expr Val Cont [f64]}
    {kCase4 : Val f64 → Val f64 → Val f64 → Expr Val Cont [f64]}
    {kCase5 : Val f64 → Val f64 → Val f64 → Expr Val Cont [f64]}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P)
    (hTauNN : 0 ≤ f64ValRat tauHi)
    (hTauSq : normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind gF))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hK1 : ∀ etaN inv1mcHi ctHi,
      NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN →
      (P.gKind gF = .bwen ∨ P.gWeight gF = 0) →
      wp Γ Q X (kCase1 etaN inv1mcHi ctHi) mem)
    (hK23 : ∀ etaN inv1mcHi ctHi (isPure : Bool),
      NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN →
      P.gKind gF = .elitist → 0 < P.gWeight gF →
      wp Γ Q X (kCase23 etaN inv1mcHi ctHi isPure) mem)
    (hK4 : ∀ etaN inv1mcHi ctHi,
      NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN →
      P.gKind gF = .groupSgl →
      wp Γ Q X (kCase4 etaN inv1mcHi ctHi) mem)
    (hK5 : ∀ etaN inv1mcHi ctHi,
      NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN →
      P.gKind gF = .groupSgl → betaPtr ≠ 0#64 →
      wp Γ Q X (kCase5 etaN inv1mcHi ctHi) mem) :
    wp Γ Q X
      (dispatchSlice probPtr betaPtr tauHi ps.n g0 g1 kd gw kCase1 kCase23 kCase4 kCase5) mem := by
  unfold dispatchSlice
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hg1p : g1.toNat ≤ P.p := by omega
  sym =>
    fsteps_nogrp; fcall hMulHi; rename_i nuHi hNuHi
    fsteps_nogrp; fcall hSubLo; rename_i denomLo hDenomLo
    fsteps_nogrp
    fjoin0_same
    · fsteps_nogrp; tactic => exact hPinf out0 mem hPres0 hf0
    fsteps_nogrp; fcall hDivHi; rename_i coeffHi hCoeffHi
    fsteps_nogrp; fcall hMulHi; rename_i nEtaHi hNEtaHi
    fsteps_nogrp; fcall hDivHi; rename_i etaN hEtaN
    fsteps_nogrp; fcall hSubLo; rename_i oneMcLo hOneMcLo
    fsteps_nogrp
    fjoin0_same
    · fsteps_nogrp; tactic => exact hPinf out0 mem hPres0 hf0
    fsteps_nogrp; fcall hDivHi; rename_i inv1mcHi hInv1mcHi
    fsteps_nogrp; fcall hMulHi; rename_i ctHi hCtHi
    fsteps_nogrp
    fjoin0_same
    · fsteps_nogrp; tactic => exact hPinf out0 mem hPres0 hf0
    fsteps_nogrp
    ftactic =>
      have hdenF := (f64IsFinite_iff_expMask denomLo).mpr (by assumption)
      have hdenPos : 0 < f64ValRat denomLo := (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
      have homcF := (f64IsFinite_iff_expMask oneMcLo).mpr (by assumption)
      have homcPos : 0 < f64ValRat oneMcLo := (fcmpLeaf_gt_zero_iff homcF).mp (by assumption)
      have hinvF := (f64IsFinite_iff_expMask inv1mcHi).mpr (by assumption)
      have hetaNF : f64IsFinite etaN = true := (f64IsFinite_iff_expMask etaN).mpr (by assumption)
      have hctF : f64IsFinite ctHi = true := (f64IsFinite_iff_expMask ctHi).mpr (by assumption)
      have hOne : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
      have hUVal : f64ValRat (4368491638549381120 : BitVec 64) = u64 := f64ValRat_u64
      have hEtaVal : f64ValRat (1 : BitVec 64) = 2 * eta64 := f64ValRat_ivEta
      obtain ⟨_, hnuF, hdenLe⟩ := hDenomLo hdenF; rw [hOne] at hdenLe
      obtain ⟨hcoeffF, _, hctLe⟩ := hCtHi hctF
      obtain ⟨_, _, _, hinvLe⟩ := hInv1mcHi hinvF; rw [hOne] at hinvLe
      obtain ⟨_, _, homcLe⟩ := hOneMcLo homcF; rw [hOne] at homcLe
      obtain ⟨_, _, _, hcoeffLe⟩ := hCoeffHi hcoeffF
      obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hEtaN hetaNF
      obtain ⟨hnfF, _, hnuLe⟩ := hNuHi hnuF
      obtain ⟨_, _, hnEtaLe⟩ := hNEtaHi hnEtaF
      have hnf := uitofp64_exact_lt_2_53 ps.n.toNat (by unfold bwenMaxDim at hnM; omega)
      have hnfV : f64ValRat (f64OfInt (ps.n.toNat : Int)) = (P.n : Rat) := by rw [hnf.2, hPn]
      have hnuBd : (P.n : Rat) * u64 ≤ f64ValRat nuHi := by rw [← hnfV, ← hUVal]; exact hnuLe
      have hnEtaBd : (P.n : Rat) * eta64 ≤ f64ValRat nEtaHi := by
        rw [hnfV, hEtaVal] at hnEtaLe
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
        grind
      have hetaNBd : ((P.n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN := by
        have hdiv := Rat.mul_le_mul_of_nonneg_right hnEtaBd
          (rat_div_nonneg (a := (1 : Rat)) (by decide) hdenPos)
        have he1 : ((P.n : Rat) * eta64) * (1 / f64ValRat denomLo) =
            ((P.n : Rat) * eta64) / f64ValRat denomLo := by grind
        have he2 : f64ValRat nEtaHi * (1 / f64ValRat denomLo) =
            f64ValRat nEtaHi / f64ValRat denomLo := by grind
        grind
      have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
        Rat.le_trans (rat_div_nonneg (a := (1 : Rat)) (by decide) homcPos) hinvLe
      have hcoeffNN : 0 ≤ f64ValRat coeffHi := by
        have h1 : 0 ≤ f64ValRat nuHi :=
          Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuBd
        exact Rat.le_trans (rat_div_nonneg h1 hdenPos) hcoeffLe
      have hctNN : 0 ≤ f64ValRat ctHi := Rat.le_trans (Rat.mul_nonneg hcoeffNN hTauNN) hctLe
      have hNormCtx : NormDotCtx P.n θ inv1mcHi ctHi etaN :=
        ⟨nuHi, denomLo, coeffHi, oneMcLo, tauHi, hnuBd, hdenLe, hdenPos,
          hcoeffLe, hetaNBd, homcLe, homcPos, hinvLe, hinvNN, hTauNN, hTauSq, hctLe, hctNN⟩
      -- === Case 1: `kd == BWEN_KIND_BWEN || gw == 0.0` ===
      fjoin0_same (P.gKind gF = .bwen ∨ P.gWeight gF = 0)
      · rename_i hBwenOrZero
        exact hK1 etaN inv1mcHi ctHi hNormCtx hBwenOrZero
      -- Case 1 entry -> else call `bwen_group_is_pure`
      sym =>
        fsteps_nogrp
        · tactic =>
            left
            have hkd0 : kd = 0#32 := by assumption
            rw [hkd0] at hkdDec; unfold decodeBlockKind at hkdDec
            exact (Option.some.inj hkdDec).symm
        · tactic =>
            right
            rw [← hgwV]; exact (fcmpLeaf_eq_zero_iff hgwF).mp (by assumption)
        ftactic =>
          have hkdNe0 : kd ≠ 0#32 := by assumption
          have hgwNe0 : f64ValRat gw ≠ 0 := by
            intro h0
            have := (fcmpLeaf_eq_zero_iff hgwF).mpr h0
            have hcf : fcmpLeaf .eq .d gw 0#64 = false := by assumption
            rw [this] at hcf; cases hcf
          have hgwPos : 0 < P.gWeight gF := by
            have := P.hgWeight gF; rw [← hgwV] at this ⊢; grind
          refine grp_is_pure_wp hPure rfl hf0 hVal hg01 hg1p fun isPure => ?_
          sym =>
            fsteps_nogrp
            · -- === `kd == BWEN_KIND_ELITIST` (Cases 2 & 3) ===
              ftactic =>
                have hKindEl : P.gKind gF = .elitist := by
                  have hkd1 : kd = 1#32 := by assumption
                  rw [hkd1] at hkdDec; unfold decodeBlockKind at hkdDec
                  exact (Option.some.inj hkdDec).symm
                exact hK23 etaN inv1mcHi ctHi isPure hNormCtx hKindEl hgwPos
            -- === `kd == BWEN_KIND_GROUP_SGL` (Cases 4 & 5) ===
            ftactic =>
              have hKindSgl : P.gKind gF = .groupSgl := by
                have hkdNe1 : kd ≠ 1#32 := by assumption
                have hkd0 : kd.toNat ≠ 0 := fun h => hkdNe0 (BitVec.eq_of_toNat_eq h)
                have hkd1 : kd.toNat ≠ 1 := fun h => hkdNe1 (BitVec.eq_of_toNat_eq h)
                unfold decodeBlockKind at hkdDec
                cases hk : kd.toNat with
                | zero => omega
                | succ n =>
                  cases n with
                  | zero => omega
                  | succ m =>
                    cases m with
                    | zero => rw [hk] at hkdDec; exact (Option.some.inj hkdDec).symm
                    | succ _ => rw [hk] at hkdDec; cases hkdDec
              fjoin0_same
              · exact hK4 etaN inv1mcHi ctHi hNormCtx hKindSgl
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hK5 etaN inv1mcHi ctHi hNormCtx hKindSgl (by assumption)

set_option maxHeartbeats 300000 in
private theorem bwen_group_conj_header_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    {kAfter : Val i64 → Val i64 → Val i64 → Val i32 → Val f64 → Expr Val Cont [f64]}
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) (hgF : gF = ⟨g.toNat, hg⟩)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hK : ∀ g0 g1 kd gw,
      g0.toNat = P.g0 gF → g1.toNat = P.g1 gF →
      decodeBlockKind kd.toNat = some (P.gKind gF) →
      f64IsFinite gw = true → f64ValRat gw = P.gWeight gF →
      wp Γ Q X (kAfter ps.n g0 g1 kd gw) mem) :
    wp Γ Q X (headerSlice probPtr g kAfter) mem := by
  subst hgF
  unfold headerSlice
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hngP : P.ng ≤ P.p := P.hng
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hg0E := valid_grp_g0 hVal hg
  have hg1E := valid_grp_g1 hVal hg
  have hgkE := valid_grp_kind_w hVal hg
  have hFlatUnf0 := hf0; unfold GrpFlat at hFlatUnf0
  sym =>
    fsteps_nogrp
    ftactic =>
      fjoin_same (fun (g0 : BitVec 64) => g0.toNat = P.g0 ⟨g.toNat, hg⟩)
      · rename_i g0 hg0
        sym =>
          fsteps_nogrp
          ftactic =>
            fjoin_same (fun (g1 : BitVec 64) => g1.toNat = P.g1 ⟨g.toNat, hg⟩)
            · rename_i g1 hg1
              sym =>
                fsteps_nogrp
                ftactic =>
                  fjoin_same (fun (kd : BitVec 32) =>
                    decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hg⟩))
                  · rename_i kd hkd
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        fjoin_same (fun (gw : BitVec 64) =>
                          f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩)
                        · rename_i gw hgwF hgwV
                          exact hK g0 g1 kd gw hg0 hg1 hkd hgwF hgwV
                        · -- Entry for `gw`
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have h0 : ps.nGroups = 0#64 := by assumption
                                exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero', (hgkE.1 h0).2]⟩
                            · ftactic =>
                                have hne : ps.nGroups ≠ 0#64 := by assumption
                                have hPos := grpFlat_split_grp_pos hf0 hne
                                clear hFlatUnf0
                                have ⟨_, hgwL, _, hgwF, hgwV⟩ := hgkE.2 hne
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    rw [getElem_eq_getD pb.gWws 0#64 (by omega) rfl]
                                    exact ⟨hgwF, hgwV⟩
                  · -- Entry for `kd`
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have h0 : ps.nGroups = 0#64 := by assumption
                          rw [(hgkE.1 h0).1]; rfl
                      · ftactic =>
                          have hne : ps.nGroups ≠ 0#64 := by assumption
                          have hPos := grpFlat_split_grp_pos hf0 hne
                          clear hFlatUnf0
                          have ⟨hgkL, _, hgkD, _, _⟩ := hgkE.2 hne
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              rw [getElem_eq_getD pb.gKindWs 0#32 (by omega) rfl]; exact hgkD
            · -- Entry for `g1`
              sym =>
                fsteps_nogrp
                · tactic => have h0 : ps.nGroups = 0#64 := (by assumption); exact (hg1E.1 h0).symm
                · ftactic =>
                    have hne : ps.nGroups ≠ 0#64 := by assumption
                    have hPos := grpFlat_split_grp_pos hf0 hne
                    clear hFlatUnf0
                    have ⟨hgpL, hgpV⟩ := hg1E.2 hne
                    have hPpos := valid_ng_pos hVal hne
                    have hgl := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
                    have hg1N : (g + 1#64).toNat = g.toNat + 1 :=
                      bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        rw [setWidth64_toNat_32]
                        rw [getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]; exact hgpV
      · -- Entry for `g0`
        sym =>
          fsteps_nogrp
          · tactic => have h0 : ps.nGroups = 0#64 := (by assumption); exact (hg0E.1 h0).symm
          · ftactic =>
              have hne : ps.nGroups ≠ 0#64 := by assumption
              have hPos := grpFlat_split_grp_pos hf0 hne
              clear hFlatUnf0
              have ⟨hgpL, hgpV⟩ := hg0E.2 hne
              sym =>
                fsteps_nogrp
                tactic =>
                  rw [setWidth64_toNat_32]
                  rw [getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]; exact hgpV

/-- `bwen_group_conj_hi` satisfies `bwenGroupConjHiSpec` across all 5 Tier-1/Tier-2 cases. -/
public theorem bwen_group_conj_hi_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec) :
    ∀ xs m Q X, bwenGroupConjHiSpec xs m Q X → Func.wp Γ bwen_group_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, thetaWs, out0, R, hm, hVal, hbetaL, hthetaL, _hthetaFin,
      _hTauF, hTauNN, hTauSq, hg, hQ⟩
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hQflat : GrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R :=
    fun r outL ml hPr hf hB =>
      hQ r outL ml ⟨hPr.1, hPr.2.1, hPr.2.2.1, hPr.2.2.2.1, hPr.2.2.2.2.1,
        hPr.2.2.2.2.2.1, hPr.2.2.2.2.2.2, mem_of_grpFlat hf⟩ hB
  have hPinf : GrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R :=
    fun outL ml hPr hf =>
      hQflat ivPInfBits outL ml hPr hf fun hfin => by rw [f64IsFinite_pinf] at hfin; cases hfin
  have hPres0 : OutPres out0 out0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem :=
    grpFlat_of_mem hm
  refine func_wp_eq (headerSlice_eq probPtr g betaPtr thetaPtr outPtr tauHi) ?_
  refine bwen_group_conj_header_wp hVal hg rfl hf0
    fun g0 g1 kd gw hg0Eq hg1Eq hkdDec hgwF hgwV => ?_
  change wp Γ Q X
    (bwenGroupConjAfterHeaderSub probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw) mem
  rw [dispatchSlice_eq probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw]
  refine bwen_group_conj_dispatch_wp hSubLo hMulHi hDivHi hPure hVal hTauNN hTauSq
    hg0Eq hg1Eq hkdDec hgwF hgwV hPres0 hf0 hPinf ?_ ?_ ?_ ?_
  · intro etaN inv1mcHi ctHi hNormCtx hBwenOrZero
    exact case1_bwen_wp hAddHi hDot hDotNorm hEncPair hCoord hVal hthetaL
      hg0Eq hg1Eq hBwenOrZero hNormCtx hPres0 hf0 hQflat hPinf
  · intro etaN inv1mcHi ctHi isPure hNormCtx hKindEl hgwPos
    exact case2_3_elitist_wp hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi hDotNorm hEncPair hCoord
      hVal hbetaL hthetaL hg0Eq hg1Eq hKindEl hgwV hgwPos hNormCtx hPres0 hf0 hQflat hPinf
  · intro etaN inv1mcHi ctHi hNormCtx hKindSgl
    exact case4_pure_sgl_wp hAddHi hSubHi hMulHi hSqrtHi hDotNorm hEncPair hVal hthetaL
      hg0Eq hg1Eq hKindSgl hgwF hgwV hNormCtx hPres0 hf0 hQflat hPinf
  · intro etaN inv1mcHi ctHi hNormCtx hKindSgl hbetaNe
    exact case5_gen_sgl_wp hDn hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hSqrtHi hDotNorm
      hEncPair hCoord hVal hbetaNe (hbetaL hbetaNe) hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV
      hNormCtx hPres0 hf0 hQflat hPinf

#assert_std3 bwen_group_conj_hi_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHi
