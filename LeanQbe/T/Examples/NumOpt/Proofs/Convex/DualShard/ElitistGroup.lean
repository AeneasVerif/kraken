/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.ElitistGroup`: Elitist L12 Group Evaluator WP Proof (`<= std3`)

Verifies `bwen_ds_elitist_group_eval` (`bwen_dual_shard.h`) with `0` `sorry` and `0`
`maxHeartbeats` overrides.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ElitistGroup

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem elitist_pure_blockConj_ds (P : UnifiedProb) (g : Fin P.effNg)
    (v : RVec P.p) {mHi twoGwLo res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g)
    (hmNN : 0 ≤ mHi)
    (hmBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v j - P.lamPos j ≤ mHi ∧ -v j - P.lamNeg j ≤ mHi)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hres : ratSq mHi / twoGwLo ≤ res) :
    P.BlockConjBound g v res := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (v j)
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  have hbase := P.blockConj_elitist g v u (fun _ => 0) hkind hgw hmNN
    (fun j h1 h2 => by
      have ⟨hp, hn⟩ := hmBd j h1 h2
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      dsimp only [u]; unfold ratSoftAsym
      by_cases hgt : P.lamPos j < v j
      · simp only [hgt, ↓reduceIte, rat_abs_eq]; split <;> grind
      · by_cases hlt : v j < -P.lamNeg j
        · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]; split <;> grind
        · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]; split <;> grind)
    (fun j _ _ z _ _ => by
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq z :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg z)
      have hvu : -P.lamNeg j ≤ v j - u j ∧ v j - u j ≤ P.lamPos j := by
        dsimp only [u]; unfold ratSoftAsym
        by_cases hgt : P.lamPos j < v j
        · simp [hgt]; grind
        · by_cases hlt : v j < -P.lamNeg j
          · simp [hgt, hlt]; grind
          · simp [hgt, hlt]; grind
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      by_cases hz : 0 ≤ z
      · by_cases hz0 : z ≤ 0
        · have : z = 0 := by grind
          subst this; simp [ratSq]; grind
        · simp only [hz, hz0, ↓reduceIte]
          have := Rat.mul_le_mul_of_nonneg_right hvu.2 hz; grind
      · have hz' : z ≤ 0 := by grind
        simp only [hz, hz', ↓reduceIte]
        have := Rat.mul_le_mul_of_nonneg_right (by grind : -(v j - u j) ≤ P.lamNeg j)
          (by grind : 0 ≤ -z); grind)
  rw [h0sum] at hbase
  have hdivLe : ratSq mHi / (2 * P.gWeight g) ≤ ratSq mHi / twoGwLo := by
    have h1 := rat_one_div_le_one_div htwo htwoLe
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (ratSq_nonneg mHi)
    grind
  exact blockConjBound_mono hbase (by grind)

private theorem elitist_gen_blockConj_ds (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {uMax twoGwLo h1 h2 res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g)
    (huMaxNN : 0 ≤ uMax)
    (huBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax)
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        (v j - u j) * z ≤ P.penCoord j z + c j)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hh1 : ratSq uMax / twoGwLo ≤ h1)
    (hh2 : rangeSum (P.g0 g) (P.g1 g) c ≤ h2)
    (hres : h1 + h2 ≤ res) :
    P.BlockConjBound g v res := by
  have hbase := P.blockConj_elitist g v u c hkind hgw huMaxNN huBd hcBd
  have hdivLe : ratSq uMax / (2 * P.gWeight g) ≤ ratSq uMax / twoGwLo := by
    have h1' := rat_one_div_le_one_div htwo htwoLe
    have h2' := Rat.mul_le_mul_of_nonneg_left h1' (ratSq_nonneg uMax)
    grind
  exact blockConjBound_mono hbase (by grind)

/-! ## 3. `bwen_ds_elitist_group_eval_wp` -/

private c0_subexpr! dsElitistLoop1Sub from bwen_ds_elitist_group_eval_body at
  [to_group, body 0, to_group, body 0, to_group, body 0,
   after_call "bwen_ds_group_is_pure"]

private c0_subexpr! dsElitistLoop2Sub from bwen_ds_elitist_group_eval_body at
  [to_group, body 0, to_group, body 0, to_group, body 0,
   after_call "bwen_ds_group_is_pure", to_group, body 0, to_jnz, jnzF]

private c0_subexpr! dsElitistFinSub from dsElitistLoop2Sub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzF]

private theorem ds_elitist_fin_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr g0Bv g1Bv gwW regTot mHi uMax h2Hi : BitVec 64}
    {isPure : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hgLt : g.toNat < psEffNg ps) (hngNe : ps.nGroups ≠ 0#64)
    (hKindEl : (pb.gKindWs.getD g.toNat 0#32).toNat = 1)
    (hgwPos : 0 < f64ValRat (pb.gWws.getD g.toNat 0#64))
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hmHiNN : 0 ≤ f64ValRat mHi) (huMaxNN : 0 ≤ f64ValRat uMax)
    (hAllCols1 : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hXdone : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat → ValidatedColX pb ps.n.toNat c)
    (hPureInv : isPure = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < g1Bv.toNat →
          let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k
          v - P.lamPos k ≤ f64ValRat mHi ∧ -v - P.lamNeg k ≤ f64ValRat mHi)
    (hGenInv : isPure = false → f64IsFinite h2Hi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∃ uVec cVec : RVec P.p,
          rangeSum g0Bv.toNat g1Bv.toNat cVec ≤ f64ValRat h2Hi ∧
          (∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < g1Bv.toNat →
            (uVec k).abs ≤ f64ValRat uMax ∧
            ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
              (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k - uVec k) * z ≤
                P.penCoord k z + cVec k))
    (hRegTotBd : f64IsFinite regTot = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
        let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
        ∃ s_g : Rat, 0 ≤ s_g ∧
          rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
          P.blockPen ⟨g.toNat, hg⟩ β s_g ≤ f64ValRat regTot)
    (hmeL : DsOutMetaEq outL out0)
    (hs4L : abL.s4Ws.length = 4) (ha2L : abL.a2Ws.length = 4)
    (hv1L : abL.vloWs.length = ab0.vloWs.length) (hv2L : abL.vhiWs.length = ab0.vhiWs.length)
    (hcnL : abL.cnWs.length = ab0.cnWs.length) (hscrEq : abL.scrBs = ab0.scrBs)
    (hmLU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
          outL.inv_1mc_hi, outL.ct_hi, outL.eta_n, outL.partial_conj_hi, outL.partial_reg_hi,
          outL.pS4, outL.pA2_4, outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
          outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
        DsAuxMem out0 abL ⋆ R) mL)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      (ok = true →
        (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
          ValidatedColMeta pb c ∧ ValidatedColX pb ps.n.toNat c ∧
          ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
          let v : RVec P.p := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))
          f64IsFinite out'.partial_conj_hi = true ∧ f64IsFinite out'.partial_reg_hi = true ∧
          P.BlockConjBound ⟨g.toNat, hg⟩ v (f64ValRat out'.partial_conj_hi) ∧
          ∃ s_g : Rat, 0 ≤ s_g ∧
            rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
            P.blockPen ⟨g.toNat, hg⟩ β s_g ≤ f64ValRat out'.partial_reg_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (dsElitistFinSub outPtr gwW isPure regTot mHi uMax h2Hi) mL := by
  unfold dsElitistFinSub
  have hngPos : ps.nGroups.toNat > 0 := by
    have : ps.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h); omega
  have hF0 : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (by omega)
  have hgLtN : g.toNat < ps.nGroups.toNat := by
    unfold psEffNg at hgLt; simp only [hF0, Bool.false_eq_true, ↓reduceIte] at hgLt; exact hgLt
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  sym =>
    fcall hMulLo; rename_i twoGwLo h2GwLo
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun _ m' => m' = mL)
        (fun _ _ m' hm' => by
          subst m'
          sym => fsteps; tactic =>
            let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
            refine hFail outE abL _ hmeL hs4L ha2L hv1L hv2L hcnL hscrEq ?_
            rw [dsAuxMem_eq_of_meta (out1 := outE) abL hmeL]
            dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
              BwenDsOutStruct.toWords, outE, bwenErrDualNonfin]; simp only [hngNe, ↓reduceIte]
            framecalc)
        (fun Jf hJf => by
          sym =>
            fsteps_nogrp
            all_goals ftactic => try (guard_target = mL = mL; rfl)
            all_goals ftactic =>
              have h2F : f64IsFinite twoGwLo = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have h2Pos : 0 < f64ValRat twoGwLo := (fcmpLeaf_gt_zero_iff h2F).mp (by assumption)
              obtain ⟨_, _, h2Le⟩ := h2GwLo h2F
              rw [f64ValRat_two'] at h2Le
              refine wp_join_group (ts := [f64])
                (fun (conjHi, ()) m' => m' = mL ∧
                  (f64IsFinite conjHi = true →
                    ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
                      P.BlockConjBound ⟨g.toNat, hg⟩
                        (P.xtVec (fun i =>
                          f64ValRat (thetaWs.getD i.val 0#64))) (f64ValRat conjHi)))
                (fun _ (conjHi, ()) m' ⟨hm', hConjBd⟩ => by
                  subst m'
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := []) (fun _ m'' => m'' = mL)
                        (fun _ _ m'' hm'' => by
                          subst m''
                          sym => fsteps; tactic =>
                            let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
                            refine hFail outE abL _ hmeL hs4L ha2L hv1L hv2L hcnL hscrEq ?_
                            rw [dsAuxMem_eq_of_meta (out1 := outE) abL hmeL]
                            dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                              BwenDsOutStruct.toWords, outE, bwenErrDualNonfin]
                            simp only [hngNe, ↓reduceIte]; framecalc)
                        (fun Jf2 hJf2 => by
                          sym =>
                            fsteps_nogrp
                            all_goals ftactic => try (guard_target = mL = mL; rfl)
                            all_goals tactic =>
                              have hconjF : f64IsFinite conjHi = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hregF : f64IsFinite regTot = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              let outF : BwenDsOutStruct := { outL with
                                partial_conj_hi := conjHi, partial_reg_hi := regTot,
                                  screenedCount := 0#64 }
                              refine hQ true outF abL _ hmeL hs4L ha2L hv1L hv2L hcnL hscrEq ?_ fun
                                _ =>
                                ⟨fun c hc1 hc2 =>
                                   let h1 := hAllCols1 c (by omega) (by omega)
                                   ⟨h1.1, hXdone c (by omega) (by omega), h1.2⟩,
                                 fun P hVal hg =>
                                   ⟨hconjF, hregF, hConjBd hconjF P hVal hg,
                                     hRegTotBd hregF P hVal hg⟩⟩
                              rw [dsAuxMem_eq_of_meta (out1 := outF) abL hmeL]
                              dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords,
                                BwenDsOutMem, BwenDsOutStruct.toWords, outF]
                              simp only [hngNe, ↓reduceIte]; framecalc))
                (fun Jc hJc => by
                  have hinvNN : 0 ≤ (f64ValRat twoGwLo).inv := by
                    have h := rat_div_nonneg (a := (1 : Rat)) (by decide) h2Pos
                    rw [Rat.div_def, Rat.one_mul] at h; exact h
                  cases isPure
                  · sym =>
                      fsteps_nogrp
                      fcall hMulHi; rename_i uSq hUSq
                      fsteps_nogrp
                      fcall hDivHi; rename_i h1Hi hH1Hi
                      fsteps_nogrp
                      fcall hAddHi; rename_i conjHi hConjHi
                      fsteps_nogrp
                      tactic =>
                        refine ⟨rfl, fun hconjF P hVal hg => ?_⟩
                        obtain ⟨hh1F, hh2F, haddLe⟩ := hConjHi hconjF
                        obtain ⟨huSqF, _, _, hdivLe⟩ := hH1Hi hh1F
                        obtain ⟨_, _, huSqLe⟩ := hUSq huSqF
                        have hPng : P.ng > 0 := by have := hVal.2.2.1; omega
                        have hG2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPng
                        have hkdEq : P.gKind ⟨g.toNat, hg⟩ = .elitist := by
                          have h := (hG2.2 ⟨g.toNat, hg⟩).1
                          rw [hKindEl] at h; unfold decodeBlockKind at h
                          simp only [Option.some.injEq] at h; exact h.symm
                        have hgwEqP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
                          rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2
                        have h2Le' : f64ValRat twoGwLo ≤ 2 * P.gWeight ⟨g.toNat, hg⟩ :=
                          hgwEqP ▸ h2Le
                        have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                        have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                        obtain ⟨uVec, cVec, hsumC, hbdC⟩ := hGenInv rfl hh2F P hVal
                        rw [hg0N, hg1N, hg0Eq, hg1Eq] at hsumC hbdC
                        have hSqDiv : ratSq (f64ValRat uMax) / f64ValRat twoGwLo ≤
                          f64ValRat h1Hi := by
                          have hm := Rat.mul_le_mul_of_nonneg_right huSqLe hinvNN
                          unfold ratSq; rw [Rat.div_def] at hdivLe ⊢; exact Rat.le_trans hm hdivLe
                        exact elitist_gen_blockConj_ds P ⟨g.toNat, hg⟩ _ uVec cVec
                          hkdEq (by rw [← hgwEqP, hgwEq]; exact hgwPos) huMaxNN
                          (fun c h1 h2 => (hbdC c h1 h2).1)
                          (fun c h1 h2 z hl hh => (hbdC c h1 h2).2 z hl hh)
                          h2Pos h2Le' hSqDiv hsumC haddLe
                  · sym =>
                      fsteps_nogrp
                      fcall hMulHi; rename_i mSq hMSq
                      fsteps_nogrp
                      fcall hDivHi; rename_i conjHi hConjHi
                      fsteps_nogrp
                      tactic =>
                        refine ⟨rfl, fun hconjF P hVal hg => ?_⟩
                        obtain ⟨hmSqF, _, _, hdivLe⟩ := hConjHi hconjF
                        obtain ⟨_, _, hmSqLe⟩ := hMSq hmSqF
                        have hPng : P.ng > 0 := by have := hVal.2.2.1; omega
                        have hG2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPng
                        have hkdEq : P.gKind ⟨g.toNat, hg⟩ = .elitist := by
                          have h := (hG2.2 ⟨g.toNat, hg⟩).1
                          rw [hKindEl] at h; unfold decodeBlockKind at h
                          simp only [Option.some.injEq] at h; exact h.symm
                        have hgwEqP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
                          rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2
                        have h2Le' : f64ValRat twoGwLo ≤ 2 * P.gWeight ⟨g.toNat, hg⟩ :=
                          hgwEqP ▸ h2Le
                        have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                        have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                        have hSqDiv : ratSq (f64ValRat mHi) / f64ValRat twoGwLo ≤
                          f64ValRat conjHi := by
                          have hm := Rat.mul_le_mul_of_nonneg_right hmSqLe hinvNN
                          unfold ratSq; rw [Rat.div_def] at hdivLe ⊢; exact Rat.le_trans hm hdivLe
                        exact elitist_pure_blockConj_ds P ⟨g.toNat, hg⟩ _
                          hkdEq (by rw [← hgwEqP, hgwEq]; exact hgwPos) hmHiNN
                          (fun c h1 h2 =>
                            hPureInv rfl P hVal c
                              (by rw [hg0N, hg0Eq]; exact h1) (by rw [hg1N, hg1Eq]; exact h2))
                          h2Pos h2Le' hSqDiv))

private c0_subexpr! dsElitistKLoopSub from dsElitistLoop2Sub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, body 0]

private c0_subexpr! dsElitistKPureSub from dsElitistKLoopSub at
  [to_group, body 0, to_jnz, jnzT, after_call "bwen_ds_enclose_cache", to_jnz, jnzT, to_group,
    entry, to_jnz, jnzT]

private theorem ds_elitist_kpure_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jbr : Cont [f64, f64, f64]}
    {probPtr betaPtr thetaPtr outPtr g0Bv j2 k2 mK uK h2K : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 out3 : BwenDsOutStruct} {ab0 ab3 : DsAuxBufs} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMeta : ValidatedMeta ps pb) (hngNe : ps.nGroups ≠ 0#64)
    (hjk2 : (j2 + k2).toNat = j2.toNat + k2.toNat) (hjk2Lt : (j2 + k2).toNat < ps.p.toNat)
    (hmKF : f64IsFinite mK = true) (hmKNN : 0 ≤ f64ValRat mK)
    (_huKF : f64IsFinite uK = true) (_huKNN : 0 ≤ f64ValRat uK)
    (hEnc : f64ValRat out3.tmp_lo ≤
      dot (fun i : Fin ps.n.toNat =>
        f64ValRat (pb.xWs.getD ((j2.toNat + k2.toNat) * ps.n.toNat + i.val) 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ∧
      dot (fun i : Fin ps.n.toNat =>
        f64ValRat (pb.xWs.getD ((j2.toNat + k2.toNat) * ps.n.toNat + i.val) 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ≤
      f64ValRat out3.tmp_hi)
    (hPureK : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j2.toNat + k2.toNat →
        let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
        v - P.lamPos c ≤ f64ValRat mK ∧ -v - P.lamNeg c ≤ f64ValRat mK)
    (hme30 : DsOutMetaEq out3 out0)
    (hs4L : ab3.s4Ws.length = 4) (ha2L : ab3.a2Ws.length = 4)
    (hv1L : ab3.vloWs.length = ab0.vloWs.length) (hv2L : ab3.vhiWs.length = ab0.vhiWs.length)
    (hcnL : ab3.cnWs.length = ab0.cnWs.length) (hscrEq : ab3.scrBs = ab0.scrBs)
    (hm3U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
          ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
          ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆
        array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws ⋆ array64 betaPtr betaWs ⋆
        array64 thetaPtr thetaWs ⋆
        array64 outPtr [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi,
          out3.tmp_lo, out3.tmp_hi, out3.inv_1mc_hi, out3.ct_hi, out3.eta_n,
          out3.partial_conj_hi, out3.partial_reg_hi, out3.pS4, out3.pA2_4,
          out3.pCacheVlo, out3.pCacheVhi, out3.pCacheCn, out3.pScreenOut,
          out3.screenBase, out3.certified, out3.screenedCount, out3.errCode] ⋆
        DsAuxMem out0 ab3 ⋆ R) m3)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' → Q (false, ()) m')
    (hJbr : ∀ (mN : BitVec 64),
      f64IsFinite mN = true → 0 ≤ f64ValRat mN →
      (∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j2.toNat + (k2.toNat + 1) →
          let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
          v - P.lamPos c ≤ f64ValRat mN ∧ -v - P.lamNeg c ≤ f64ValRat mN) →
      Jbr (mN, uK, h2K, ()) m3) :
    wp Γ Q X (dsElitistKPureSub probPtr outPtr mK uK h2K (j2 + k2) out3.tmp_lo out3.tmp_hi (Jbr,
      ())) m3 := by
  unfold dsElitistKPureSub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [f64])
        (fun (sj, ()) m' => m' = m3 ∧
          (f64IsFinite sj = true →
            let vLo := out3.tmp_lo
            let vHi := out3.tmp_hi
            let lp := pb.lpWs.getD (j2.toNat + k2.toNat) 0#64
            let ln := pb.lnWs.getD (j2.toNat + k2.toNat) 0#64
            0 ≤ f64ValRat sj ∧
            ∀ v : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
              v - f64ValRat lp ≤ f64ValRat sj ∧ -v - f64ValRat ln ≤ f64ValRat sj))
        (fun _ (sj, ()) m' ⟨hm', hsjBd⟩ => by
          subst m'
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hsjF : f64IsFinite sj = true :=
                  (f64IsFinite_iff_expMask sj).mpr (by assumption)
                refine wp_join_group (ts := [f64])
                  (fun (mNext, ()) m' => m' = m3 ∧
                    f64IsFinite mNext = true ∧ f64ValRat mK ≤ f64ValRat mNext ∧
                    f64ValRat sj ≤ f64ValRat mNext)
                  (fun _ (mNext, ()) m' ⟨hm', hmNF, hmKLe, hsjLe⟩ => by
                    subst m'
                    refine hJbr mNext hmNF (Rat.le_trans hmKNN hmKLe) fun P hVal c hc1 hc2 => ?_
                    by_cases heq : c.val = j2.toNat + k2.toNat
                    · have hPn := hVal.1
                      have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      have hCc := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c
                      have hdotEq : dot (fun i : Fin ps.n.toNat =>
                          f64ValRat (pb.xWs.getD ((j2.toNat + k2.toNat) * ps.n.toNat + i.val) 0#64))
                          (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
                          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c := by
                        unfold dot UnifiedProb.xtVec UnifiedProb.col
                        have hEqFn : ∀ {m1 m2 : Nat} (hm : m1 = m2) (f1 : Fin m1 →
                          Rat) (f2 : Fin m2 → Rat),
                            (∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) →
                            finSum f1 = finSum f2 := by
                          intro m1 m2 hm f1 f2 hall; subst hm
                          exact finSum_congr fun i => hall i.val i.isLt i.isLt
                        refine hEqFn hPn _ _ fun i hi1 hi2 => ?_
                        dsimp only; rw [hPn, ← heq, (hX ⟨i, hi2⟩ c).2]
                      have hsj2 := (hsjBd hsjF).2 _ (hdotEq ▸ hEnc.1) (hdotEq ▸ hEnc.2)
                      rw [← heq, hCc.2.1, hCc.2.2.2.1] at hsj2
                      exact ⟨Rat.le_trans hsj2.1 hsjLe, Rat.le_trans hsj2.2 hsjLe⟩
                    · have hprev := hPureK P hVal c hc1 (by omega)
                      exact ⟨Rat.le_trans hprev.1 hmKLe, Rat.le_trans hprev.2 hmKLe⟩)
                  (fun Jm hJm => by
                    sym =>
                      fsteps
                      · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite hmKF)
                      · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite hsjF)
                      · tactic =>
                          have hgt := (fcmpLeaf_eq_rat_gt hmKF hsjF).mp (by assumption)
                          exact ⟨rfl, hmKF, Rat.le_refl, Rat.le_of_lt hgt⟩
                      · tactic =>
                          have hle := f64_le_of_not_gt hmKF hsjF (by assumption)
                          exact ⟨rfl, hsjF, hle, Rat.le_refl⟩)
            · tactic =>
                let outE : BwenDsOutStruct := { out3 with errCode := bwenErrDualNonfin }
                refine hFail outE ab3 _ hme30 hs4L ha2L hv1L hv2L hcnL hscrEq ?_
                rw [dsAuxMem_eq_of_meta (out1 := outE) ab3 hme30]
                dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                  BwenDsOutStruct.toWords, outE, bwenErrDualNonfin]; simp only [hngNe, ↓reduceIte]
                framecalc)
        (fun Jsh hJsh => by
          sym =>
            fsteps
            fcall hSubHi; rename_i sp hsp
            fsteps
            fcall hSubHi; rename_i sn hsn
            fsteps
            all_goals tactic =>
              refine ⟨rfl, fun hRetF => ?_⟩
              first
              | exact absurd (by decide) ((f64IsFinite_iff_expMask _).mp hRetF)
              | (have hspF : f64IsFinite sp = true := (f64IsFinite_iff_expMask sp).mpr (by grind)
                 have hsnF : f64IsFinite sn = true := (f64IsFinite_iff_expMask sn).mpr (by grind)
                 have hglp : pb.lpWs[j2.toNat + k2.toNat]'(by omega) =
                   pb.lpWs.getD (j2.toNat + k2.toNat) 0#64 :=
                   getElem_eq_getD _ 0#64 (by omega) rfl
                 have hgln : pb.lnWs[j2.toNat + k2.toNat]'(by omega) =
                   pb.lnWs.getD (j2.toNat + k2.toNat) 0#64 :=
                   getElem_eq_getD _ 0#64 (by omega) rfl
                 rw [hglp] at hsp; rw [hgln] at hsn
                 refine ⟨(ds_soft_hi_bounds (v := f64ValRat out3.tmp_lo) Rat.le_refl
                   (Rat.le_trans hEnc.1 hEnc.2) hsp hsn hspF hsnF rfl (by grind)).2.1,
                   fun v hv1 hv2 =>
                     (ds_soft_hi_bounds hv1 hv2 hsp hsn hspF hsnF rfl (by grind)).2.2⟩))

set_option maxHeartbeats 400000 in
private theorem ds_elitist_kloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {J2 : Cont [i64, f64, f64, f64]}
    {probPtr betaPtr thetaPtr outPtr g0Bv g1Bv cap j2 mHi uMax h2Hi cnt : BitVec 64}
    {isPure : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs s4N a2N : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mD : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hngNe : ps.nGroups ≠ 0#64)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hAllCols1 : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hj2Lo : g0Bv.toNat ≤ j2.toNat) (hcntCases : cnt = 4#64 ∨ cnt = 1#64)
    (hcntBound : j2.toNat + cnt.toNat ≤ g1Bv.toNat)
    (hmHiF : f64IsFinite mHi = true) (hmHiNN : 0 ≤ f64ValRat mHi)
    (huMaxF : f64IsFinite uMax = true) (huMaxNN : 0 ≤ f64ValRat uMax)
    (hPureInv : isPure = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < j2.toNat →
          let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k
          v - P.lamPos k ≤ f64ValRat mHi ∧ -v - P.lamNeg k ≤ f64ValRat mHi)
    (hGenInv : isPure = false → f64IsFinite h2Hi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∃ uVec cVec : RVec P.p,
          rangeSum g0Bv.toNat j2.toNat cVec ≤ f64ValRat h2Hi ∧
          (∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < j2.toNat →
            (uVec k).abs ≤ f64ValRat uMax ∧
            ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
              (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k - uVec k) * z ≤
                P.penCoord k z + cVec k))
    (hs4NL : s4N.length = 4) (ha2NL : a2N.length = 4)
    (hDotOk : ∀ t : Nat, t < cnt.toNat →
      DsColDotNormOk pb ps.n.toNat thetaWs (j2.toNat + t) (s4N.getD t 0#64) (a2N.getD t 0#64))
    (hmeL : DsOutMetaEq outL out0)
    (hv1L : abL.vloWs.length = ab0.vloWs.length) (hv2L : abL.vhiWs.length = ab0.vhiWs.length)
    (hcnL : abL.cnWs.length = ab0.cnWs.length) (hscrEq : abL.scrBs = ab0.scrBs)
    (hmD : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 { abL with s4Ws := s4N, a2Ws := a2N } ⋆ R) mD)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' → Q (false, ()) m')
    (hDone : ∀ (mK uK h2K : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs) (m2 : Mem 64),
      f64IsFinite mK = true → 0 ≤ f64ValRat mK →
      f64IsFinite uK = true → 0 ≤ f64ValRat uK →
      (isPure = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j2.toNat + cnt.toNat →
            let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
            v - P.lamPos c ≤ f64ValRat mK ∧ -v - P.lamNeg c ≤ f64ValRat mK) →
      (isPure = false → f64IsFinite h2K = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∃ uVec cVec : RVec P.p,
            rangeSum g0Bv.toNat (j2.toNat + cnt.toNat) cVec ≤ f64ValRat h2K ∧
            (∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j2.toNat + cnt.toNat →
              (uVec c).abs ≤ f64ValRat uK ∧
              ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
                  P.penCoord c z + cVec c)) →
      DsOutMetaEq out2 out0 → ab2.s4Ws.length = 4 → ab2.a2Ws.length = 4 →
      ab2.vloWs.length = ab0.vloWs.length → ab2.vhiWs.length = ab0.vhiWs.length →
      ab2.cnWs.length = ab0.cnWs.length → ab2.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 →
      J2 (j2 + cnt, mK, uK, h2K, ()) m2) :
    wp Γ Q X (dsElitistKLoopSub probPtr betaPtr outPtr out0.pS4 out0.pA2_4 isPure cap
      (J2, ()) j2 mHi uMax h2Hi cnt) mD := by
  unfold dsElitistKLoopSub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let abD : DsAuxBufs := { abL with s4Ws := s4N, a2Ws := a2N }
  refine wp_loop_inv (ts := [f64, f64, f64, i64])
    (fun (mK, uK, h2K, k2, ()) m2 =>
      k2.toNat ≤ cnt.toNat ∧
      f64IsFinite mK = true ∧ 0 ≤ f64ValRat mK ∧
      f64IsFinite uK = true ∧ 0 ≤ f64ValRat uK ∧
      (isPure = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j2.toNat + k2.toNat →
            let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
            v - P.lamPos c ≤ f64ValRat mK ∧ -v - P.lamNeg c ≤ f64ValRat mK) ∧
      (isPure = false → f64IsFinite h2K = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∃ uVec cVec : RVec P.p,
            rangeSum g0Bv.toNat (j2.toNat + k2.toNat) cVec ≤ f64ValRat h2K ∧
            (∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j2.toNat + k2.toNat →
              (uVec c).abs ≤ f64ValRat uK ∧
              ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
                  P.penCoord c z + cVec c)) ∧
      ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
        DsOutMetaEq out2 out0 ∧
        ab2.s4Ws = s4N ∧ ab2.a2Ws = a2N ∧
        ab2.vloWs.length = ab0.vloWs.length ∧
        ab2.vhiWs.length = ab0.vhiWs.length ∧
        ab2.cnWs.length = ab0.cnWs.length ∧ ab2.scrBs = ab0.scrBs ∧
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
          DsAuxMem out0 ab2 ⋆ R) m2)
    (fun (_, _, _, k2, ()) _ => cnt.toNat - k2.toNat)
    (fun Jk hJk => by
      sym => fsteps_nogrp; tactic =>
        have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
        exact ⟨by rw [h0]; exact Nat.zero_le _, hmHiF, hmHiNN, huMaxF, huMaxNN,
          fun h => by rw [h0, Nat.add_zero]; exact hPureInv h,
          fun h1 h2 => by rw [h0, Nat.add_zero]; exact hGenInv h1 h2,
          outL, abD, hmeL, rfl, rfl, hv1L, hv2L, hcnL, hscrEq, hmD⟩)
    (fun Jk (mK, uK, h2K, k2, ()) m2 hinvK ihK => ?_)
  rcases hinvK with ⟨hk2Le, hmKF, hmKNN, huKF, huKNN, hPureK, hGenK,
    out2, ab2, hme2, hs4Eq, ha2Eq, hv1L2, hv2L2, hcnL2, hscrEq2, hm2⟩
  have hm2S : (array64 out0.pS4 s4N ⋆ array64 out0.pA2_4 a2N ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
       array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
       (if out0.pCacheVlo = 0#64 then emp
        else array64 out0.pCacheVlo ab2.vloWs ⋆
             array64 out0.pCacheVhi ab2.vhiWs ⋆
             array64 out0.pCacheCn ab2.cnWs) ⋆
       (if out0.pScreenOut = 0#64 then emp
        else array (t := i8) out0.pScreenOut ab2.scrBs) ⋆ R)) m2 := by
    unfold DsAuxMem at hm2; rw [hs4Eq, ha2Eq] at hm2; exact sep_cast hm2 (by ac_rfl)
  clear hm2
  sym =>
    fsteps_nogrp
    · -- Body `k2 < cnt`: `bwen_ds_enclose_cache` then pure vs general
      ftactic =>
        have hm2 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
            DsAuxMem out0 ab2 ⋆ R) m2 := by
          unfold DsAuxMem; rw [hs4Eq, ha2Eq]; exact sep_cast hm2S (by ac_rfl)
        clear hm2S
        have hk2Lt : k2.toNat < cnt.toNat := by assumption
        have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
        have hjk2 : (j2 + k2).toNat = j2.toNat + k2.toNat :=
          bv64_add_toNat j2 k2 (by omega)
        have hjk2Lt : (j2 + k2).toNat < ps.p.toNat := by omega
        have hdn := hDotOk k2.toNat hk2Lt
        have hcm := (hAllCols1 (j2.toNat + k2.toNat) (by omega) (by omega)).1
        have hgs4 : s4N[k2.toNat]'(by omega) = s4N.getD k2.toNat 0#64 :=
          getElem_eq_getD _ 0#64 (by omega) rfl
        have hga2 : a2N[k2.toNat]'(by omega) = a2N.getD k2.toNat 0#64 :=
          getElem_eq_getD _ 0#64 (by omega) rfl
        have hmEnc : (BwenDsOutMem outPtr out2 ⋆
            (if out2.pCacheVlo = 0#64 then emp
             else array64 out2.pCacheVlo ab2.vloWs ⋆
                  array64 out2.pCacheVhi ab2.vhiWs ⋆
                  array64 out2.pCacheCn ab2.cnWs) ⋆
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
             array64 thetaPtr thetaWs ⋆
             array64 out0.pS4 ab2.s4Ws ⋆ array64 out0.pA2_4 ab2.a2Ws ⋆
             (if out0.pScreenOut = 0#64 then emp
              else array (t := i8) out0.pScreenOut ab2.scrBs) ⋆ R)) m2 := by
          unfold DsAuxMem at hm2
          rw [← hme2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.1,
              ← hme2.2.2.2.2.2.2.2.1] at hm2
          exact sep_cast hm2 (by ac_rfl)
        clear hm2
        refine head_wp_call
          (vs := (s4N[k2.toNat]'(by omega), a2N[k2.toNat]'(by omega),
            j2 + k2, outPtr, ())) rfl
          (hEncCache (s4N[k2.toNat]'(by omega), a2N[k2.toNat]'(by omega),
            j2 + k2, outPtr, ()) m2 _ X ⟨out2, ab2.vloWs, ab2.vhiWs, ab2.cnWs, _,
            hmEnc, fun hne => by
              have h := hCacheL (fun h0 => hne (hme2.2.2.2.2.2.1.trans h0))
              omega,
            fun okE out3 vlo' vhi' cn' m3 hme3 _ hv1' hv2' hcn' hm3 hokE => ?_⟩)
        clear hmEnc
        have hme30 : DsOutMetaEq out3 out0 := dsOutMetaEq_trans hme3 hme2
        let ab3 : DsAuxBufs :=
          { ab2 with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
        have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
            DsAuxMem out0 ab3 ⋆ R) m3 := by
          unfold DsAuxMem; dsimp only [ab3]
          rw [hme2.2.2.2.2.2.1, hme2.2.2.2.2.2.2.1,
              hme2.2.2.2.2.2.2.2.1] at hm3
          exact sep_cast hm3 (by ac_rfl)
        clear hm3
        cases okE
        · sym =>
            fsteps_nogrp
            tactic =>
              exact hFail out3 ab3 m3 hme30 (by rw [hs4Eq, hs4NL])
                (by rw [ha2Eq, ha2NL]) (hv1'.trans hv1L2)
                (hv2'.trans hv2L2) (hcn'.trans hcnL2) hscrEq2
                (by rw [dsAuxMem_eq_of_meta ab3 hme30]; exact hm3Full)
        obtain ⟨hvLoF, hvHiF, hEncBd⟩ := hokE rfl
        have hCtx2 : DualCtxSound ps.n.toNat thetaWs out2 := by
          unfold DualCtxSound at hCtx ⊢
          rwa [← hme2.1, ← hme2.2.1, ← hme2.2.2.1] at hCtx
        obtain ⟨errHi, cnHi, _, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩ :=
          hEncBd hCtx2.2.2.2.1 hCtx2.2.2.2.2.2.1
        rw [hgs4] at hloLe hhiGe
        rw [hga2] at hcaSq
        have hEnc : f64ValRat out3.tmp_lo ≤
            dot (fun i : Fin ps.n.toNat =>
              f64ValRat (pb.xWs.getD ((j2.toNat + k2.toNat) * ps.n.toNat + i.val) 0#64))
              (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ∧
            dot (fun i : Fin ps.n.toNat =>
              f64ValRat (pb.xWs.getD ((j2.toNat + k2.toNat) * ps.n.toNat + i.val) 0#64))
              (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ≤
            f64ValRat out3.tmp_hi :=
          ds_cs_dot_enclose hCtx2 hcnF hcnNN hdn.2.2.2.2.1 hdn.2.2.2.2.2
            hcaSq herrLe hloLe hhiGe
        have hm3U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
              ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
              ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
            array64 ps.pHi pb.hiWs ⋆
            array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws ⋆ array64 betaPtr betaWs ⋆
            array64 thetaPtr thetaWs ⋆
            array64 outPtr [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi,
              out3.tmp_lo, out3.tmp_hi, out3.inv_1mc_hi, out3.ct_hi, out3.eta_n,
              out3.partial_conj_hi, out3.partial_reg_hi, out3.pS4, out3.pA2_4,
              out3.pCacheVlo, out3.pCacheVhi, out3.pCacheCn, out3.pScreenOut,
              out3.screenBase, out3.certified, out3.screenedCount, out3.errCode] ⋆
            DsAuxMem out0 ab3 ⋆ R) m3 := by
          unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
            BwenDsOutStruct.toWords at hm3Full
          simp only [hngNe, ↓reduceIte] at hm3Full; exact sep_cast hm3Full (by ac_rfl)
        clear hm3Full
        have hk1 := bv64_add1_toNat k2 (by omega)
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [f64, f64, f64])
              (fun (mN, uN, h2N, ()) m' => m' = m3 ∧
                f64IsFinite mN = true ∧ 0 ≤ f64ValRat mN ∧
                f64IsFinite uN = true ∧ 0 ≤ f64ValRat uN ∧
                (isPure = true →
                  ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                    ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j2.toNat + (k2.toNat + 1) →
                      let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
                      v - P.lamPos c ≤ f64ValRat mN ∧ -v - P.lamNeg c ≤ f64ValRat mN) ∧
                (isPure = false → f64IsFinite h2N = true →
                  ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                    ∃ uVec cVec : RVec P.p,
                      rangeSum g0Bv.toNat (j2.toNat + (k2.toNat + 1)) cVec ≤ f64ValRat h2N ∧
                      (∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j2.toNat + (k2.toNat + 1) →
                        (uVec c).abs ≤ f64ValRat uN ∧
                        ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                          (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
                            P.penCoord c z + cVec c)))
              (fun _ (mN, uN, h2N, ()) m' ⟨hm', hmNF, hmNNN, huNF, huNNN, hPN, hGN⟩ => by
                subst m'
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hk1]; omega
                  · tactic =>
                      have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                          array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
                          DsAuxMem out0 ab3 ⋆ R) m3 := by
                        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                          BwenDsOutStruct.toWords
                        simp only [hngNe, ↓reduceIte]; exact sep_cast hm3U (by ac_rfl)
                      refine ⟨by rw [hk1]; omega, hmNF, hmNNN, huNF, huNNN,
                        by rw [hk1]; exact hPN, by rw [hk1]; exact hGN,
                        out3, ab3, hme30, hs4Eq, ha2Eq, hv1'.trans hv1L2,
                        hv2'.trans hv2L2, hcn'.trans hcnL2, hscrEq2, hm3Full⟩)
              (fun Jbr hJbr => by
                cases isPure
                · -- `is_pure = false`: general Elitist infimal convolution
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [f64]) (fun _ m' => m' = m3)
                        (fun _ (uj, ()) m' hm' => by
                          subst m'
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [f64])
                                (fun (uNext, ()) m' => m' = m3 ∧
                                  (f64IsFinite uj = true →
                                    f64IsFinite uNext = true ∧ f64ValRat uK ≤ f64ValRat uNext ∧
                                    (f64ValRat uj).abs ≤ f64ValRat uNext))
                                (fun _ (uNext, ()) m' ⟨hm', huNextBd⟩ => by
                                  subst m'
                                  sym =>
                                    fsteps_nogrp
                                    fcall hSubLo; rename_i wLo hwLo
                                    fsteps_nogrp
                                    fcall hSubHi; rename_i wHi hwHi
                                    fsteps_nogrp
                                    ftactic =>
                                      have hm3Full : (ProbMem probPtr ps pb ⋆
                                        array64 betaPtr betaWs ⋆
                                          array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
                                          DsAuxMem out0 ab3 ⋆ R) m3 := by
                                        unfold ProbMem BwenProbMem BwenProbStruct.toWords
                                          BwenDsOutMem
                                          BwenDsOutStruct.toWords
                                        simp only [hngNe, ↓reduceIte]
                                        exact sep_cast hm3U (by ac_rfl)
                                      refine head_wp_call (vs :=
                                        (probPtr, j2 + k2, wLo, wHi, ())) rfl
                                        (hCoordConj (probPtr, j2 + k2, wLo, wHi, ()) m3 _ X ⟨ps, pb,
                                          array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                                          BwenDsOutMem outPtr out3 ⋆ DsAuxMem out0 ab3 ⋆ R,
                                          sep_cast hm3Full (by ac_rfl),
                                          hMeta, hjk2Lt, hjk2 ▸ hcm, fun cj hcj => ?_⟩)
                                      clear hm3Full
                                      sym =>
                                        fsteps_nogrp
                                        · fcall hAddHi; rename_i h2Next hH2Next
                                          fsteps_nogrp
                                          tactic =>
                                            have hcjF : f64IsFinite cj = true :=
                                              (f64IsFinite_iff_expMask cj).mpr (by assumption)
                                            obtain ⟨hwLoF, hwHiF, hcc⟩ := hcj hcjF
                                            obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
                                            obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
                                            obtain ⟨huNF, huKLe, huAbsLe⟩ := huNextBd hujF
                                            refine ⟨rfl, hmKF, hmKNN, huNF,
                                              Rat.le_trans huKNN huKLe,
                                              (fun h => nomatch h), fun _ h2NF P hVal => ?_⟩
                                            obtain ⟨hh2F, _, haddLe⟩ := hH2Next h2NF
                                            obtain ⟨uP, cP, hsumP, hbdP⟩ := hGenK rfl hh2F P hVal
                                            have hPp := hVal.2.1
                                            let uN : RVec P.p := fun c =>
                                              if c.val = j2.toNat +
                                                k2.toNat then f64ValRat uj else uP c
                                            let cN : RVec P.p := fun c =>
                                              if c.val = j2.toNat +
                                                k2.toNat then f64ValRat cj else cP c
                                            refine ⟨uN, cN, ?_, fun c hc1 hc2 => ?_⟩
                                            · rw [← Nat.add_assoc]; dsimp only [cN]
                                              rw [rangeSum_update (p :=
                                                P.p) (by omega) (by omega) cP _]; grind
                                            · dsimp only [uN, cN]
                                              by_cases heq : c.val = j2.toNat + k2.toNat
                                              · simp only [heq, ↓reduceIte]
                                                refine ⟨huAbsLe,
                                                  fun z hloS hhiS => ?_⟩
                                                have hPn := hVal.1
                                                have hX :=
                                                  hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                have hdotEq : dot (fun i : Fin ps.n.toNat =>
                                                    f64ValRat (pb.xWs.getD ((j2.toNat +
                                                      k2.toNat) * ps.n.toNat + i.val) 0#64))
                                                    (fun i : Fin ps.n.toNat =>
                                                      f64ValRat (thetaWs.getD i.val 0#64)) =
                                                    P.xtVec (fun i =>
                                                      f64ValRat (thetaWs.getD i.val 0#64)) c := by
                                                  unfold dot UnifiedProb.xtVec UnifiedProb.col
                                                  have hEqFn : ∀ {m1 m2 : Nat} (hm : m1 =
                                                    m2) (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat),
                                                      (∀ k (h1 : k < m1) (h2 : k < m2),
                                                        f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) →
                                                      finSum f1 = finSum f2 := by
                                                    intro m1 m2 hm f1 f2 hall; subst hm
                                                    exact finSum_congr fun i =>
                                                      hall i.val i.isLt i.isLt
                                                  refine hEqFn hPn _ _ fun i hi1 hi2 => ?_
                                                  dsimp only; rw [hPn, ← heq, (hX ⟨i, hi2⟩ c).2]
                                                rw [hdotEq] at hEnc
                                                have h1 := hcc P hVal (by omega)
                                                  (P.xtVec (fun i =>
                                                    f64ValRat (thetaWs.getD i.val 0#64)) c -
                                                      f64ValRat uj) z
                                                  (by grind) (by grind)
                                                have hfin : (⟨(j2 + k2).toNat, by
                                                  omega⟩ : Fin P.p) = c :=
                                                  Fin.ext (hjk2.trans heq.symm)
                                                rw [hfin] at h1; exact h1 hloS hhiS
                                              · simp only [heq, ↓reduceIte]
                                                have hprev := hbdP c hc1 (by omega)
                                                exact ⟨Rat.le_trans hprev.1 huKLe, hprev.2⟩
                                        · tactic =>
                                            let outE : BwenDsOutStruct :=
                                              { out3 with errCode := bwenErrDualInfeas }
                                            refine hFail outE ab3 _ hme30 (by rw [hs4Eq, hs4NL])
                                              (by rw [ha2Eq, ha2NL]) (hv1'.trans hv1L2)
                                              (hv2'.trans hv2L2) (hcn'.trans hcnL2) hscrEq2 ?_
                                            rw [dsAuxMem_eq_of_meta (out1 := outE) ab3 hme30]
                                            dsimp only [ProbMem, BwenProbMem,
                                              BwenProbStruct.toWords, BwenDsOutMem,
                                              BwenDsOutStruct.toWords, outE, bwenErrDualInfeas]
                                            simp only [hngNe, ↓reduceIte]; framecalc)
                                (fun Jum hJum => by
                                  sym =>
                                    fsteps
                                    · tactic =>
                                        exact ⟨rfl, fun _ =>
                                          absurd (by assumption)
                                            (not_abs_gt_expMask_of_finite huKF)⟩
                                    · tactic =>
                                        refine ⟨rfl, fun hujF => ?_⟩
                                        have habsF : f64IsFinite (uj &&& 0x7FFFFFFFFFFFFFFF#64) =
                                          true := by rwa [f64IsFinite_fabs]
                                        exact absurd (by assumption)
                                          (not_abs_gt_expMask_of_finite habsF)
                                    · tactic =>
                                        refine ⟨rfl, fun hujF => ?_⟩
                                        have habsF : f64IsFinite (uj &&& 0x7FFFFFFFFFFFFFFF#64) =
                                          true := by rwa [f64IsFinite_fabs]
                                        have hgt :=
                                          (fcmpLeaf_eq_rat_gt huKF habsF).mp (by assumption)
                                        rw [f64ValRat_fabs] at hgt
                                        exact ⟨huKF, Rat.le_refl, Rat.le_of_lt hgt⟩
                                    · tactic =>
                                        refine ⟨rfl, fun hujF => ?_⟩
                                        have habsF : f64IsFinite (uj &&& 0x7FFFFFFFFFFFFFFF#64) =
                                          true := by rwa [f64IsFinite_fabs]
                                        have hle := f64_le_of_not_gt huKF habsF (by assumption)
                                        rw [f64ValRat_fabs] at hle ⊢
                                        exact ⟨habsF, hle, Rat.le_refl⟩))
                        (fun Juj hJuj => by
                          clear hMeta hCtx hCacheL hAllCols1 hPureInv hGenInv hDotOk hmeL
                            hmD hFail hm3U hEnc hPureK hGenK hJbr
                          sym =>
                            fsteps
                            all_goals tactic => exact rfl)
                · -- `is_pure = true`: hand off to `ds_elitist_kpure_wp`
                  refine ⟨fun _ => ?_, fun h => nomatch h⟩
                  have hs4_3 : ab3.s4Ws.length = 4 := by dsimp only [ab3]; rw [hs4Eq, hs4NL]
                  have ha2_3 : ab3.a2Ws.length = 4 := by dsimp only [ab3]; rw [ha2Eq, ha2NL]
                  fsplit_wp (ds_elitist_kpure_wp (ab3 :=
                    ab3) hSubHi hMeta hngNe hjk2 hjk2Lt hmKF hmKNN huKF huKNN
                    hEnc (hPureK rfl) hme30 hs4_3 ha2_3
                    (hv1'.trans hv1L2) (hv2'.trans hv2L2) (hcn'.trans hcnL2) hscrEq2 hm3U hFail
                    (fun mN hmNF hmNNN hPN => hJbr (mN, uK, h2K, ()) m3
                      ⟨rfl, hmNF, hmNNN, huKF, huKNN, fun _ => hPN, fun h => nomatch h⟩)))
    · -- Exit inner loop `k2 = cnt`: hand off to `hDone`
      tactic =>
        have hm2 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
            DsAuxMem out0 ab2 ⋆ R) m2 := by
          unfold DsAuxMem; rw [hs4Eq, ha2Eq]; exact sep_cast hm2S (by ac_rfl)
        have hk2Eq : k2.toNat = cnt.toNat := by omega
        exact hDone mK uK h2K out2 ab2 m2 hmKF hmKNN huKF huKNN
          (hk2Eq ▸ hPureK) (hk2Eq ▸ hGenK) hme2
          (by rw [hs4Eq, hs4NL]) (by rw [ha2Eq, ha2NL])
          hv1L2 hv2L2 hcnL2 hscrEq2 hm2

private theorem elitist_reg_tot_bound
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs : List (BitVec 64)}
    {g g0Bv g1Bv gwW regHi l1Hi l1Sq gwL1Sq halfGw regTot : BitVec 64}
    (hKindEl : (pb.gKindWs.getD g.toNat 0#32).toNat = 1)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hReg1 : f64IsFinite regHi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        rangeSum g0Bv.toNat g1Bv.toNat
          (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regHi)
    (hL1 : f64IsFinite l1Hi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        rangeSum g0Bv.toNat g1Bv.toNat
          (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat l1Hi)
    (hL1Sq : f64IsFinite l1Sq = true → f64IsFinite l1Hi = true ∧ f64IsFinite l1Hi = true ∧
      f64ValRat l1Hi * f64ValRat l1Hi ≤ f64ValRat l1Sq)
    (hGwL1Sq : f64IsFinite gwL1Sq = true → f64IsFinite gwW = true ∧ f64IsFinite l1Sq = true ∧
      f64ValRat gwW * f64ValRat l1Sq ≤ f64ValRat gwL1Sq)
    (hHalfGw : f64IsFinite halfGw = true →
      f64IsFinite (4602678819172646912 : BitVec 64) = true ∧ f64IsFinite gwL1Sq = true ∧
      f64ValRat (4602678819172646912 : BitVec 64) * f64ValRat gwL1Sq ≤ f64ValRat halfGw)
    (hRegTot : f64IsFinite regTot = true → f64IsFinite regHi = true ∧ f64IsFinite halfGw = true ∧
      f64ValRat regHi + f64ValRat halfGw ≤ f64ValRat regTot)
    (hngNe : ps.nGroups ≠ 0#64) :
    f64IsFinite regTot = true →
    ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      ∃ s_g : Rat, 0 ≤ s_g ∧
        rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
        P.blockPen ⟨g.toNat, hg⟩ β s_g ≤ f64ValRat regTot := by
  intro hRTF P hVal hg
  obtain ⟨hregF, hhalfF, haddLe⟩ := hRegTot hRTF
  obtain ⟨_, hgwSqF, hhalfLe⟩ := hHalfGw hhalfF
  obtain ⟨_, hl1SqF, hgwLe⟩ := hGwL1Sq hgwSqF
  obtain ⟨hl1F, _, hl1SqLe⟩ := hL1Sq hl1SqF
  have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
  have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
  have hbase := hReg1 hregF P hVal; have hl1b := hL1 hl1F P hVal
  rw [hg0N, hg1N, hg0Eq, hg1Eq] at hbase hl1b
  have hngPos : ps.nGroups.toNat > 0 := by
    have : ps.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h); omega
  have hPng : P.ng > 0 := by have := hVal.2.2.1; omega
  have hG2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPng
  have hkdEq : P.gKind ⟨g.toNat, hg⟩ = .elitist := by
    have h := (hG2.2 ⟨g.toNat, hg⟩).1
    rw [hKindEl] at h; unfold decodeBlockKind at h; simp only [Option.some.injEq] at h; exact h.symm
  have hgwEqP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
    rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2
  have hHalfEq : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
  rw [hHalfEq] at hhalfLe; rw [hgwEqP] at hgwLe
  have hl1NN : 0 ≤ rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩)
      (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) :=
    rangeSum_nonneg fun c _ _ => rat_abs_nonneg _
  have hSqLe : ratSq (rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩)
      (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs)) ≤ f64ValRat l1Sq := by
    have h1 := ratSq_le_of_le_nonneg hl1NN hl1b; unfold ratSq at h1 ⊢; grind
  have hm1 := Rat.mul_le_mul_of_nonneg_left hSqLe (P.hgWeight ⟨g.toNat, hg⟩)
  have hm2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hm1 hgwLe)
    (rat_div_nonneg (a := (1 : Rat)) (b := (2 : Rat)) (by decide) (by decide))
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let sg : Rat := rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) + 1
  have hsqNN := rangeSum_nonneg (p := P.p) (g0 := P.g0 ⟨g.toNat, hg⟩) (g1 := P.g1 ⟨g.toNat, hg⟩)
    (f := fun c => ratSq (β c)) (fun c _ _ => ratSq_nonneg (β c))
  refine ⟨sg, by dsimp only [sg]; grind, ?_, ?_⟩
  · let s : Rat := rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c))
    change s ≤ ratSq (s + 1)
    have h1 : 0 ≤ s * s := Rat.mul_nonneg hsqNN hsqNN
    have h3 : ratSq (s + 1) = s * s + 2 * s + 1 := by
      unfold ratSq; rw [Rat.add_mul, Rat.mul_add, Rat.mul_add]; grind
    rw [h3]; have hsnn : 0 ≤ s := hsqNN; grind
  unfold UnifiedProb.blockPen; simp only [hkdEq]; grind

private theorem ds_elitist_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr g0Bv g1Bv gwW regHi l1Hi sgRn : BitVec 64} {isPure : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hgLt : g.toNat < psEffNg ps) (hngNe : ps.nGroups ≠ 0#64)
    (hKindEl : (pb.gKindWs.getD g.toNat 0#32).toNat = 1)
    (hgwPos : 0 < f64ValRat (pb.gWws.getD g.toNat 0#64))
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (_hPureOk : isPure = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < g1Bv.toNat →
          P.rho k = 0 ∧ P.lo k = none ∧ P.hi k = none)
    (hAllCols1 : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hReg1 : f64IsFinite regHi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        rangeSum g0Bv.toNat g1Bv.toNat
          (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regHi)
    (hL1 : f64IsFinite l1Hi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        rangeSum g0Bv.toNat g1Bv.toNat
          (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat l1Hi)
    (hmU0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
          out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
          out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
          out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
        DsAuxMem out0 ab0 ⋆ R) mem)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      (ok = true →
        (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
          ValidatedColMeta pb c ∧ ValidatedColX pb ps.n.toNat c ∧
          ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
          let v : RVec P.p := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))
          f64IsFinite out'.partial_conj_hi = true ∧ f64IsFinite out'.partial_reg_hi = true ∧
          P.BlockConjBound ⟨g.toNat, hg⟩ v (f64ValRat out'.partial_conj_hi) ∧
          ∃ s_g : Rat, 0 ≤ s_g ∧
            rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
            P.blockPen ⟨g.toNat, hg⟩ β s_g ≤ f64ValRat out'.partial_reg_hi) → Q (ok, ()) m') :
    wp Γ Q X (dsElitistLoop2Sub probPtr betaPtr thetaPtr outPtr ps.n g0Bv g1Bv gwW
      out0.pS4 out0.pA2_4 isPure regHi l1Hi sgRn) mem := by
  unfold dsElitistLoop2Sub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hngPos : ps.nGroups.toNat > 0 := by
    have : ps.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h); omega
  have hF0 : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (by omega)
  have hgLtN : g.toNat < ps.nGroups.toNat := by
    unfold psEffNg at hgLt; simp only [hF0, Bool.false_eq_true, ↓reduceIte] at hgLt; exact hgLt
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' → Q (false, ()) m' :=
    fun out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' =>
      hQ false out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  sym =>
    fcall hMulHi; rename_i l1Sq hL1Sq; fsteps_nogrp
    fcall hMulHi; rename_i gwL1Sq hGwL1Sq; fsteps_nogrp
    fcall hMulHi; rename_i halfGw hHalfGw; fsteps_nogrp
    fcall hAddHi; rename_i regTot hRegTot; fsteps_nogrp
    ftactic =>
      have hRegTotBd := elitist_reg_tot_bound hKindEl hg0N hg1N hgwEq hReg1 hL1
        hL1Sq hGwL1Sq hHalfGw hRegTot hngNe
      -- Handle `if (!is_pure && !iv_is_finite(cap)) return false;` then Loop 2
      refine wp_join_group (ts := []) (fun _ m' => m' = mem)
        (fun _ _ m' hm' => by
            subst m'
            have hmPack0 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
              array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
              simp only [hngNe, ↓reduceIte]; exact sep_cast hmU0 (by ac_rfl)
            clear hmU0
            refine wp_loop_inv (ts := [i64, f64, f64, f64])
              (fun (j2, mHi, uMax, h2Hi, ()) mL =>
                g0Bv.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1Bv.toNat ∧
                f64IsFinite mHi = true ∧ 0 ≤ f64ValRat mHi ∧
                f64IsFinite uMax = true ∧ 0 ≤ f64ValRat uMax ∧
                (∀ c : Nat, g0Bv.toNat ≤ c → c < j2.toNat → ValidatedColX pb ps.n.toNat c) ∧
                (isPure = true →
                  ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                    ∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < j2.toNat →
                      let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k
                      v - P.lamPos k ≤ f64ValRat mHi ∧ -v - P.lamNeg k ≤ f64ValRat mHi) ∧
                (isPure = false → f64IsFinite h2Hi = true →
                  ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                    ∃ uVec cVec : RVec P.p,
                      rangeSum g0Bv.toNat j2.toNat cVec ≤ f64ValRat h2Hi ∧
                      (∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < j2.toNat →
                        (uVec k).abs ≤ f64ValRat uMax ∧
                        ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                          (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k - uVec k) * z ≤
                            P.penCoord k z + cVec k)) ∧
                ∃ (outL : BwenDsOutStruct) (abL : DsAuxBufs),
                  DsOutMetaEq outL out0 ∧
                  abL.s4Ws.length = 4 ∧ abL.a2Ws.length = 4 ∧
                  abL.vloWs.length = ab0.vloWs.length ∧ abL.vhiWs.length = ab0.vhiWs.length ∧
                  abL.cnWs.length = ab0.cnWs.length ∧ abL.scrBs = ab0.scrBs ∧
                  (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                    BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL)
              (fun (j2, _, _, _, ()) _ => g1Bv.toNat - j2.toNat)
              (fun J2 hJ2 => by
                sym => fsteps_nogrp; tactic =>
                  have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                  exact ⟨Nat.le_refl _, by omega,
                    f64IsFinite_zero, by rw [hz0]; decide,
                    f64IsFinite_zero, by rw [hz0]; decide,
                    fun _ h1 h2 => by omega, fun _ _ _ _ h1 h2 => by omega,
                    fun _ _ P _ => ⟨fun _ => 0, fun _ => 0,
                      by rw [rangeSum_empty, hz0]; decide,
                      fun _ h1 h2 => by omega⟩,
                    out0, ab0, dsOutMetaEq_refl out0, hs4L0, ha2L0, rfl, rfl, rfl, rfl, hmPack0⟩)
              (fun J2 (j2, mHi, uMax, h2Hi, ()) mL hinv2 ih2 => ?_)
            clear hmPack0
            rcases hinv2 with ⟨hj2Lo, hj2Hi, hmHiF, hmHiNN, huMaxF, huMaxNN, hXdone,
              hPureInv, hGenInv, outL, abL, hmeL, hs4L, ha2L, hv1L, hv2L, hcnL, hscrEq, hmL⟩
            have hmLU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                  array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws ⋆
                array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo,
                  outL.tmp_hi,
                  outL.inv_1mc_hi, outL.ct_hi, outL.eta_n, outL.partial_conj_hi,
                    outL.partial_reg_hi,
                  outL.pS4, outL.pA2_4, outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn,
                    outL.pScreenOut,
                  outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
                DsAuxMem out0 abL ⋆ R) mL := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                BwenDsOutStruct.toWords at hmL
              simp only [hngNe, ↓reduceIte] at hmL; exact sep_cast hmL (by ac_rfl)
            clear hmL
            sym =>
              fsteps_nogrp
              · -- Body `j2 < g1`: `cnt = (j2 + 4 <= g1) ? 4 : 1` -> dot4/dot1 -> inner k loop
                fstep
                ftactic =>
                  have hmL : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                    array64 thetaPtr thetaWs ⋆
                      BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL := by
                    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                      BwenDsOutStruct.toWords
                    simp only [hngNe, ↓reduceIte]; exact sep_cast hmLU (by ac_rfl)
                  have hj2Lt : j2.toNat < g1Bv.toNat := by assumption
                  have hJcnt : ∀ cnt : BitVec 64,
                      (cnt = 4#64 ∨ cnt = 1#64) ∧ j2.toNat + cnt.toNat ≤ g1Bv.toNat →
                        J (cnt, ()) mL := by
                    rintro cnt ⟨hcntCases, hcntBound⟩
                    apply hJ (cnt, ()) mL
                    sym =>
                      fsteps_nogrp
                      fstep
                      ftactic =>
                        have hJafterDot : ∀ (s4N a2N : List (BitVec 64)) (mD : Mem 64),
                            s4N.length = 4 → a2N.length = 4 →
                            (∀ t : Nat, t < cnt.toNat →
                              DsColDotNormOk pb ps.n.toNat thetaWs (j2.toNat + t)
                                (s4N.getD t 0#64) (a2N.getD t 0#64)) →
                            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                              array64 thetaPtr thetaWs ⋆
                              BwenDsOutMem outPtr outL ⋆
                              DsAuxMem out0 { abL with s4Ws := s4N, a2Ws := a2N } ⋆ R) mD →
                            J () mD := by
                          intro s4N a2N mD hs4NL ha2NL hDotOk hmD
                          apply hJ () mD
                          let abD : DsAuxBufs := { abL with s4Ws := s4N, a2Ws := a2N }
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hDoneK : ∀ (mK uK h2K : BitVec 64) (out2 : BwenDsOutStruct)
                                (ab2 : DsAuxBufs) (m2 : Mem 64),
                                  f64IsFinite mK = true → 0 ≤ f64ValRat mK →
                                  f64IsFinite uK = true → 0 ≤ f64ValRat uK →
                                  (isPure = true →
                                    ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                                      ∀ c : Fin P.p, g0Bv.toNat ≤ c.val →
                                        c.val < j2.toNat + cnt.toNat →
                                        let v :=
                                          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
                                        v - P.lamPos c ≤ f64ValRat mK ∧
                                          -v - P.lamNeg c ≤ f64ValRat mK) →
                                  (isPure = false → f64IsFinite h2K = true →
                                    ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                                      ∃ uVec cVec : RVec P.p,
                                        rangeSum g0Bv.toNat (j2.toNat + cnt.toNat) cVec ≤
                                          f64ValRat h2K ∧
                                        (∀ c : Fin P.p, g0Bv.toNat ≤ c.val →
                                          c.val < j2.toNat + cnt.toNat →
                                          (uVec c).abs ≤ f64ValRat uK ∧
                                          ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                                            (P.xtVec (fun i =>
                                              f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
                                              P.penCoord c z + cVec c)) →
                                  DsOutMetaEq out2 out0 → ab2.s4Ws.length = 4 →
                                    ab2.a2Ws.length = 4 →
                                  ab2.vloWs.length = ab0.vloWs.length →
                                    ab2.vhiWs.length = ab0.vhiWs.length →
                                  ab2.cnWs.length = ab0.cnWs.length → ab2.scrBs = ab0.scrBs →
                                  (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                    array64 thetaPtr thetaWs ⋆
                                    BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 →
                                  J2 (j2 + cnt, mK, uK, h2K, ()) m2 := by
                                intro mK uK h2K out2 ab2 m2 hmKF hmKNN huKF huKNN hPK hGK hme2 hs42
                                  ha22 hv12 hv22 hcn2 hscr2 hm2
                                have hjNext : (j2 + cnt).toNat = j2.toNat + cnt.toNat :=
                                  bv64_add_toNat j2 cnt (by omega)
                                have hmeas : g1Bv.toNat - (j2 + cnt).toNat < g1Bv.toNat -
                                  j2.toNat := by
                                  rw [hjNext]; rcases hcntCases with rfl | rfl <;> simp <;> omega
                                refine ih2 (j2 + cnt, mK, uK, h2K, ()) m2 hmeas
                                  ⟨by rw [hjNext]; omega, by rw [hjNext]; omega, hmKF, hmKNN, huKF,
                                    huKNN,
                                   fun c hc1 hc2 => ?_, by rw [hjNext]; exact hPK, by
                                     rw [hjNext]; exact hGK,
                                   out2, ab2, hme2, hs42, ha22, hv12, hv22, hcn2, hscr2, hm2⟩
                                rw [hjNext] at hc2
                                by_cases hlt : c < j2.toNat
                                · exact hXdone c hc1 hlt
                                · have ht : c - j2.toNat < cnt.toNat := by omega
                                  have hdx := (hDotOk (c - j2.toNat) ht).1
                                  rwa [show j2.toNat + (c - j2.toNat) = c by omega] at hdx
                              fsplit_wp (ds_elitist_kloop_wp (cap :=
                                r) hAddHi hSubLo hSubHi hEncCache hCoordConj
                                hMeta hCtx hbetaL hngNe hCacheL hg1LeP' hAllCols1 hj2Lo hcntCases
                                  hcntBound
                                hmHiF hmHiNN huMaxF huMaxNN hPureInv hGenInv hs4NL ha2NL hDotOk hmeL
                                hv1L hv2L hcnL hscrEq hmD hFail hDoneK)
                        clear hJ
                        let Rcs : Mem 64 → Prop :=
                          (if out0.pCacheVlo = 0#64 then emp
                           else array64 out0.pCacheVlo abL.vloWs ⋆
                                array64 out0.pCacheVhi abL.vhiWs ⋆
                                array64 out0.pCacheCn abL.cnWs) ⋆
                          (if out0.pScreenOut = 0#64 then emp
                           else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R
                        rcases hcntCases with rfl | rfl
                        · have h4n : (4#64).toNat = 4 := rfl
                          rw [h4n] at hcntBound
                          have hmD4 : (array64 out0.pS4 abL.s4Ws ⋆ array64 out0.pA2_4 abL.a2Ws ⋆
                              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                               array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆ Rcs)) mL := by
                            unfold DsAuxMem at hmL; exact sep_cast hmL (by dsimp only [Rcs]; ac_rfl)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine head_wp_call
                                (vs := (ps.pX + j2 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                                  out0.pA2_4, ())) rfl
                                (hDot4 (ps.pX + j2 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                                  out0.pA2_4, ()) mL _ X
                                  ⟨(pb.xWs.drop (j2.toNat * ps.n.toNat)).take (4 * ps.n.toNat),
                                   thetaWs, abL.s4Ws, abL.a2Ws, _, hmD4,
                                   fun mR hmR =>
                                     ⟨probMem_col4_slice (R := array64 betaPtr betaWs ⋆
                                        array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆ Rcs)
                                        (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                                      ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                        BwenDsOutMem outPtr outL ⋆ Rcs,
                                       sep_cast hmR (by ac_rfl)⟩⟩,
                                   by have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                                      have h1 : (j2.toNat + 4) * ps.n.toNat ≤
                                        ps.p.toNat * ps.n.toNat :=
                                        Nat.mul_le_mul_right ps.n.toNat (by omega)
                                      rw [Nat.add_mul, Nat.mul_comm ps.p.toNat] at h1
                                      simp [List.length_take, List.length_drop]; omega,
                                   hthL, hs4L, ha2L, hn58,
                                   fun ok4 s4' a2' mD hs4' ha2' hmD' hok4 => ?_⟩)
                              have hmDFull : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                  array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
                                  DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R) mD := by
                                unfold DsAuxMem; exact sep_cast hmD' (by dsimp only [Rcs]; ac_rfl)
                              cases ok4
                              · have hmDU : (array64 outPtr outL.toWords ⋆
                                    (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                     array64 thetaPtr thetaWs ⋆
                                     DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆
                                       R)) mD := by
                                  unfold BwenDsOutMem at hmDFull; exact sep_cast hmDFull (by ac_rfl)
                                unfold BwenDsOutStruct.toWords at hmDU; clear hmDFull hmD'
                                sym =>
                                  fsteps_nogrp; tactic =>
                                    let outE : BwenDsOutStruct :=
                                      { outL with errCode := bwenErrDualNonfin }
                                    refine hFail outE { abL with s4Ws := s4', a2Ws := a2' } _
                                      hmeL hs4' ha2' hv1L hv2L hcnL hscrEq ?_
                                    rw [dsAuxMem_eq_of_meta (out1 := outE) _ hmeL]
                                    dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                                      bwenErrDualNonfin]; framecalc
                              · sym =>
                                  fsteps_nogrp; tactic =>
                                    exact hJafterDot s4' a2' mD hs4' ha2'
                                      (fun t ht => dsColDotNormOk_of_dot4 (hok4 rfl).2 t ht) hmDFull
                        · have h1n : (1#64).toNat = 1 := rfl
                          let R1 := array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                            array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆ Rcs
                          have hmD1 : (cell64 out0.pS4 (abL.s4Ws.getD 0 0#64) ⋆
                              cell64 out0.pA2_4 (abL.a2Ws.getD 0 0#64) ⋆
                              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                               array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆ R1)) mL := by
                            unfold DsAuxMem at hmL
                            rw [array64_split_head (by omega : 1 ≤ abL.s4Ws.length),
                                array64_split_head (by omega : 1 ≤ abL.a2Ws.length)] at hmL
                            exact sep_cast hmL (by dsimp only [R1, Rcs]; ac_rfl)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine head_wp_call
                                (vs := (ps.pX + j2 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                                  out0.pA2_4, ())) rfl
                                (hDotNorm (ps.pX + j2 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                                  out0.pA2_4, ()) mL _ X
                                  ⟨(pb.xWs.drop (j2.toNat * ps.n.toNat)).take ps.n.toNat,
                                   thetaWs, abL.s4Ws.getD 0 0#64, abL.a2Ws.getD 0 0#64, _, hmD1,
                                   fun mR hmR =>
                                     ⟨probMem_col1_slice_meta (R := array64 betaPtr betaWs ⋆
                                        array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆ R1)
                                        (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                                      ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                        BwenDsOutMem outPtr outL ⋆ R1,
                                       sep_cast hmR (by ac_rfl)⟩⟩,
                                   by have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                                      have h1 : (j2.toNat + 1) * ps.n.toNat ≤
                                        ps.p.toNat * ps.n.toNat :=
                                        Nat.mul_le_mul_right ps.n.toNat (by omega)
                                      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1
                                      simp [List.length_take, List.length_drop]; omega,
                                   hthL, hn58,
                                   fun ok1 s0 a2_0 mD hmD' hok1 => ?_⟩)
                              let s4' := abL.s4Ws.set 0 s0
                              let a2' := abL.a2Ws.set 0 a2_0
                              have hs4' : s4'.length = 4 := by simp [s4', hs4L]
                              have ha2' : a2'.length = 4 := by simp [a2', ha2L]
                              have hmDFull : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                  array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
                                  DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R) mD := by
                                unfold DsAuxMem; dsimp only [s4', a2']
                                rw [← array64_join_head (by omega : 1 ≤ abL.s4Ws.length),
                                    ← array64_join_head (by omega : 1 ≤ abL.a2Ws.length)]
                                exact sep_cast hmD' (by dsimp only [R1, Rcs]; ac_rfl)
                              cases ok1
                              · have hmDU : (array64 outPtr outL.toWords ⋆
                                    (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                     array64 thetaPtr thetaWs ⋆
                                     DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆
                                       R)) mD := by
                                  unfold BwenDsOutMem at hmDFull; exact sep_cast hmDFull (by ac_rfl)
                                unfold BwenDsOutStruct.toWords at hmDU; clear hmDFull hmD'
                                sym =>
                                  fsteps_nogrp; tactic =>
                                    let outE : BwenDsOutStruct :=
                                      { outL with errCode := bwenErrDualNonfin }
                                    refine hFail outE { abL with s4Ws := s4', a2Ws := a2' } _
                                      hmeL hs4' ha2' hv1L hv2L hcnL hscrEq ?_
                                    rw [dsAuxMem_eq_of_meta (out1 := outE) _ hmeL]
                                    dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                                      bwenErrDualNonfin]; framecalc
                              · sym =>
                                  fsteps_nogrp; tactic =>
                                    refine hJafterDot s4' a2' mD hs4' ha2' (fun t ht => ?_) hmDFull
                                    rw [h1n] at ht; have ht0 : t = 0 := by omega
                                    subst ht0
                                    rw [list_getD_set_eq (by omega), list_getD_set_eq (by omega)]
                                    exact dsColDotNormOk_of_dot1 (hok1 rfl)
                  clear hJ hmL
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have h4n : (4 : BitVec 64).toNat = 4 := rfl
                        exact ⟨Or.inl rfl, by change j2.toNat + 4 ≤ g1Bv.toNat; omega⟩
                    · tactic =>
                        exact ⟨Or.inr rfl, by change j2.toNat + 1 ≤ g1Bv.toNat; omega⟩
              · -- Exit Loop 2 (`j2 = g1`): hand off to `ds_elitist_fin_wp`
                ftactic =>
                  have hj2Eq : j2.toNat = g1Bv.toNat := by omega
                  have hXdone' : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
                    ValidatedColX pb ps.n.toNat c :=
                    fun c h1 h2 => hXdone c h1 (by omega)
                  have hPureInv' : isPure = true →
                      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                        ∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < g1Bv.toNat →
                          let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k
                          v - P.lamPos k ≤ f64ValRat mHi ∧ -v - P.lamNeg k ≤ f64ValRat mHi := by
                    simpa only [hj2Eq] using hPureInv
                  have hGenInv' : isPure = false → f64IsFinite h2Hi = true →
                      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                        ∃ uVec cVec : RVec P.p,
                          rangeSum g0Bv.toNat g1Bv.toNat cVec ≤ f64ValRat h2Hi ∧
                          (∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < g1Bv.toNat →
                            (uVec k).abs ≤ f64ValRat uMax ∧
                            ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                              (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k -
                                uVec k) * z ≤
                                P.penCoord k z + cVec k) := by
                    simpa only [hj2Eq] using hGenInv
                  fsplit_wp (ds_elitist_fin_wp hAddHi hMulLo hMulHi hDivHi hgLt hngNe
                    hKindEl hgwPos hg0N hg1N hgwEq hmHiNN huMaxNN hAllCols1 hXdone'
                    hPureInv' hGenInv' hRegTotBd hmeL hs4L ha2L hv1L hv2L hcnL hscrEq hmLU hQ))
        (fun Jcap hJcap => by
          sym =>
            fsteps_nogrp
            all_goals ftactic =>
              first
              | exact rfl
              | (guard_target = Q (false, ()) _;
                 let outE : BwenDsOutStruct := { out0 with errCode := bwenErrDualNonfin };
                 refine hFail outE ab0 _ (dsOutMetaEq_refl out0) hs4L0 ha2L0 rfl rfl rfl rfl ?_;
                 rw [dsAuxMem_eq_of_meta (out1 := outE) ab0 (dsOutMetaEq_refl out0)];
                 dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                   BwenDsOutStruct.toWords, outE, bwenErrDualNonfin];
                 simp only [hngNe, ↓reduceIte]; framecalc))

private theorem ds_elitist_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr g0Bv g1Bv gwW : BitVec 64}
    {isPure : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec)
    (hCoordReg : Γ.Has "bwen_ds_coord_reg_hi" bwenDsCoordRegHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hgLt : g.toNat < psEffNg ps) (hngNe : ps.nGroups ≠ 0#64)
    (hKindEl : (pb.gKindWs.getD g.toNat 0#32).toNat = 1)
    (hgwPos : 0 < f64ValRat (pb.gWws.getD g.toNat 0#64))
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hPureOk : isPure = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∀ k : Fin P.p, g0Bv.toNat ≤ k.val → k.val < g1Bv.toNat →
          P.rho k = 0 ∧ P.lo k = none ∧ P.hi k = none)
    (hmU0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
          out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
          out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
          out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
        DsAuxMem out0 ab0 ⋆ R) mem)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      (ok = true →
        (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
          ValidatedColMeta pb c ∧ ValidatedColX pb ps.n.toNat c ∧
          ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
          let v : RVec P.p := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))
          f64IsFinite out'.partial_conj_hi = true ∧ f64IsFinite out'.partial_reg_hi = true ∧
          P.BlockConjBound ⟨g.toNat, hg⟩ v (f64ValRat out'.partial_conj_hi) ∧
          ∃ s_g : Rat, 0 ≤ s_g ∧
            rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
            P.blockPen ⟨g.toNat, hg⟩ β s_g ≤ f64ValRat out'.partial_reg_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (dsElitistLoop1Sub probPtr betaPtr thetaPtr outPtr ps.n g0Bv g1Bv gwW
      out0.pS4 out0.pA2_4 isPure) mem := by
  unfold dsElitistLoop1Sub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  have hmU1' : (array64 betaPtr betaWs ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
        out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
        out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
        out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
       array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
       array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab0 ⋆ R)) mem :=
    sep_cast hmU0 (by ac_rfl)
  clear hmU0
  generalize hRe1 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
   array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
   array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
   array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
   array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
   array64 ps.pGroupW pb.gWws ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab0 ⋆ R) = Re1 at hmU1'
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [f64, f64, f64, i64])
        (fun (regHi, l1Hi, _sgRn, j, ()) =>
          g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat ∧
          (∀ c : Nat, g0Bv.toNat ≤ c → c < j.toNat →
            ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
          (f64IsFinite regHi = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
              rangeSum g0Bv.toNat j.toNat
                (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regHi) ∧
          (f64IsFinite l1Hi = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
              rangeSum g0Bv.toNat j.toNat
                (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat l1Hi))
        (fun (_, _, _, j, ()) => g1Bv.toNat - j.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic =>
            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            exact ⟨Nat.le_refl _, Nat.le_of_lt hg0Lt1',
              fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
              fun _ _ _ => by rw [rangeSum_empty, hz0]; decide,
              fun _ _ _ => by rw [rangeSum_empty, hz0]; decide⟩)
        (fun J1 (regHi, l1Hi, sgRn, j, ()) hinv1 ih1 => ?_)
      dsimp only at hinv1
      rcases hinv1 with ⟨hjLo, hjHi, hCols1, hReg1, hL1⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjLt : j.toNat < g1Bv.toNat := by assumption
            have hmPack : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
              array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
              rw [← hRe1] at hmU1'
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
              simp only [hngNe, ↓reduceIte]; exact sep_cast hmU1' (by ac_rfl)
            refine head_wp_call (vs := (probPtr, j, betaWs[j.toNat]'(by omega), ())) rfl
              (hValCol (probPtr, j, betaWs[j.toNat]'(by omega), ()) mem _ X ⟨ps, pb,
                array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆
                  DsAuxMem out0 ab0 ⋆ R,
                sep_cast hmPack (by ac_rfl), hMeta, by omega,
                fun okV hokV => ?_⟩)
            clear hmPack
            cases okV
            · sym => fsteps_nogrp; tactic =>
                let outE : BwenDsOutStruct := { out0 with errCode := bwenErrPrimalInfeas }
                refine hFail outE ab0 _ (dsOutMetaEq_refl out0) hs4L0 ha2L0 rfl rfl rfl rfl ?_
                suffices hmE : (array64 betaPtr betaWs ⋆
                    array64 outPtr [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi, outE.tmp_lo,
                      outE.tmp_hi,
                      outE.inv_1mc_hi, outE.ct_hi, outE.eta_n, outE.partial_conj_hi,
                        outE.partial_reg_hi,
                      outE.pS4, outE.pA2_4, outE.pCacheVlo, outE.pCacheVhi, outE.pCacheCn,
                        outE.pScreenOut,
                      outE.screenBase, outE.certified, outE.screenedCount, outE.errCode] ⋆ Re1) _ by
                  rw [← hRe1] at hmE
                  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                    BwenDsOutStruct.toWords
                  simp only [hngNe, ↓reduceIte]; exact sep_cast hmE (by ac_rfl)
                dsimp only [outE, bwenErrPrimalInfeas]; framecalc
            sym =>
              fsteps_nogrp
              ftactic =>
                have ⟨hColM, hColB⟩ := hokV rfl
                rw [getElem_eq_getD betaWs 0#64 (by omega) rfl] at hColB
                have hmPack : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                  array64 thetaPtr thetaWs ⋆
                    BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
                  rw [← hRe1] at hmU1'
                  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                    BwenDsOutStruct.toWords
                  simp only [hngNe, ↓reduceIte]; exact sep_cast hmU1' (by ac_rfl)
                refine head_wp_call (vs := (probPtr, j, betaWs[j.toNat]'(by omega), ())) rfl
                  (hCoordReg (probPtr, j, betaWs[j.toNat]'(by omega), ()) mem _ X ⟨ps, pb,
                    array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆
                      DsAuxMem out0 ab0 ⋆ R,
                    sep_cast hmPack (by ac_rfl), hMeta, by omega,
                    hColM, by rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]; exact hColB.1,
                    fun cr hcr => ?_⟩)
                clear hmPack
                sym =>
                  fsteps_nogrp
                  fcall hAddHi; rename_i regNext hRegNext
                  fsteps_nogrp
                  fcall hAddHi; rename_i l1Next hL1Next
                  fsteps_nogrp
                  · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
                  · tactic =>
                      have hj1 := bv64_add1_toNat j (by omega)
                      refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, fun c hc1 hc2 => ?_,
                        fun hRN P hVal => ?_, fun hLN P hVal => ?_⟩
                      · rw [hj1] at hc2
                        by_cases hlt : c < j.toNat
                        · exact hCols1 c hc1 hlt
                        · obtain rfl : c = j.toNat := by omega
                          exact ⟨hColM, hColB⟩
                      · obtain ⟨hregF, hcrF, haddLe⟩ := hRegNext hRN
                        have hPp := hVal.2.1
                        have hStep := hcr hcrF P hVal (by omega)
                        rw [getElem_eq_getD betaWs 0#64 (by omega) rfl] at hStep
                        rw [hj1, rangeSum_step (p := P.p) (by omega) (by omega)]
                        have := hReg1 hregF P hVal; grind
                      · obtain ⟨hl1F, _, haddLe⟩ := hL1Next hLN
                        have hPp := hVal.2.1
                        rw [hj1, rangeSum_step (p := P.p) (by omega) (by omega)]
                        have hgb :=
                          getElem_eq_getD betaWs 0#64 (i := j.toNat) (by rw [hbetaL]; omega) rfl
                        have habs : f64ValRat (betaWs[j.toNat]'(by rw [hbetaL]; omega) &&&
                            9223372036854775807#64) =
                            (f64ValRat (betaWs.getD j.toNat 0#64)).abs := by
                          rw [hgb]; exact f64ValRat_fabs _
                        have := hL1 hl1F P hVal; rw [habs] at haddLe; grind
        · -- Exit loop 1: hand off to `ds_elitist_loop2_wp`
          ftactic =>
            have hj1Eq : j.toNat = g1Bv.toNat := by omega
            have hAllCols1 : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
                ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64) :=
              fun c hc1 hc2 => hCols1 c hc1 (by omega)
            have hReg1' : f64IsFinite regHi = true →
                ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                  rangeSum g0Bv.toNat g1Bv.toNat
                    (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤
                      f64ValRat regHi := by
              simpa only [hj1Eq] using hReg1
            have hL1' : f64IsFinite l1Hi = true →
                ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                  rangeSum g0Bv.toNat g1Bv.toNat
                    (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤
                      f64ValRat l1Hi := by
              simpa only [hj1Eq] using hL1
            have hmU0Back : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                  array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws ⋆
                array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
                  out0.tmp_hi,
                  out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi,
                    out0.partial_reg_hi,
                  out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn,
                    out0.pScreenOut,
                  out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
                DsAuxMem out0 ab0 ⋆ R) mem := by
              rw [← hRe1] at hmU1'; exact sep_cast hmU1' (by ac_rfl)
            fsplit_wp (ds_elitist_loop2_wp hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi
              hDotNorm hDot4 hEncCache hCoordConj hMeta hCtx hbetaL hgLt hngNe
              hKindEl hgwPos hs4L0 ha2L0 hCacheL hg0N hg1N hgwEq hg0Lt1' hg1LeP'
              hPureOk hAllCols1 hReg1' hL1' hmU0Back hQ)



public theorem bwen_ds_elitist_group_eval_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec)
    (hCoordReg : Γ.Has "bwen_ds_coord_reg_hi" bwenDsCoordRegHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec) :
    ∀ xs m Q X, bwenDsElitistGroupEvalSpec xs m Q X →
      Func.wp Γ bwen_ds_elitist_group_eval_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL, hgLt, hngNe,
     hKindEl, hgwPos, hs4L0, ha2L0, hCacheL, hQ⟩
  unfold Func.wp bwen_ds_elitist_group_eval_body
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hngPos : ps.nGroups.toNat > 0 := by
    have : ps.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h); omega
  have hF0 : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (by omega)
  have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hngPos
  have hgLtN : g.toNat < ps.nGroups.toNat := by
    unfold psEffNg at hgLt; simp only [hF0, Bool.false_eq_true, ↓reduceIte] at hgLt; exact hgLt
  have hgpL : pb.gPtrWs.length = ps.nGroups.toNat + 1 := hG.2.2.2.1
  have hgkL : pb.gKindWs.length = ps.nGroups.toNat := hG.2.2.2.2.1
  have hgwL : pb.gWws.length = ps.nGroups.toNat := hG.2.2.2.2.2.1
  have hgInfo := hG.2.2.2.2.2.2.2.2 ⟨g.toNat, hgLtN⟩
  have hg0Lt1 : (pb.gPtrWs.getD g.toNat 0#32).toNat < (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat :=
    hgInfo.1
  have hg1LeP : (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat ≤ ps.p.toNat := hgInfo.2.1
  have hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true := hgInfo.2.2.2.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  have hmU0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
        out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
        out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
        out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
      DsAuxMem out0 ab0 ⋆ R) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords at hm
    simp only [hngNe, ↓reduceIte] at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  let g0Bv := BitVec.setWidth 64 (pb.gPtrWs[g.toNat]'(by omega))
  let g1Bv := BitVec.setWidth 64 (pb.gPtrWs[g.toNat + 1]'(by omega))
  let gwW := pb.gWws[g.toNat]'(by omega)
  have hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat := by
    dsimp only [g0Bv]; unfold psGrpStart; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
    have hlt : (pb.gPtrWs[g.toNat]'(by omega)).toNat < 2 ^ 64 :=
      Nat.lt_trans (BitVec.isLt _) (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, getElem_eq_getD _ 0#32 (by omega) rfl]
  have hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat := by
    dsimp only [g1Bv]; unfold psGrpEnd; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
    have hlt : (pb.gPtrWs[g.toNat + 1]'(by omega)).toNat < 2 ^ 64 :=
      Nat.lt_trans (BitVec.isLt _) (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, getElem_eq_getD _ 0#32 (by omega) rfl]
  have hgwEq : gwW = pb.gWws.getD g.toNat 0#64 := getElem_eq_getD _ 0#64 (by omega) rfl
  -- Step 1: pack untouched arrays into `Rpre` before stepping `bwen_ds_grp_*` &
  -- `bwen_ds_group_is_pure`
  have hmPre : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array64 ps.pGroupW pb.gWws ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
        out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
        out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
        out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
      (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
       array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab0 ⋆ R)) mem :=
    sep_cast hmU0 (by ac_rfl)
  clear hmU0
  generalize hRpre : (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array (t := i32) ps.pGroupKind pb.gKindWs ⋆
    array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab0 ⋆ R) = Rpre at hmPre
  sym =>
    fsteps
    ftactic =>
      have hmU0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws ⋆
          array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
            out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
            out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
            out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
          DsAuxMem out0 ab0 ⋆ R) mem := by
        rw [← hRpre] at hmPre; exact sep_cast hmPre (by ac_rfl)
      clear hmPre
      have hmPack : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
        simp only [hngNe, ↓reduceIte]; exact sep_cast hmU0 (by ac_rfl)
      have hg0Lt1' : g0Bv.toNat < g1Bv.toNat := by
        rw [hg0N, hg1N]; unfold psGrpStart psGrpEnd
        simp only [hF0, Bool.false_eq_true, ↓reduceIte]; exact hg0Lt1
      have hg1LeP' : g1Bv.toNat ≤ ps.p.toNat := by
        rw [hg1N]; unfold psGrpEnd; simp only [hF0, Bool.false_eq_true, ↓reduceIte]; exact hg1LeP
      refine head_wp_call (vs := (probPtr, g0Bv, g1Bv, ())) rfl
        (hPure (probPtr, g0Bv, g1Bv, ()) mem _ X ⟨ps, pb,
          array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆
            DsAuxMem out0 ab0 ⋆ R,
          sep_cast hmPack (by ac_rfl), hMeta, Nat.le_of_lt hg0Lt1', hg1LeP',
          fun isPure hPureOk => ?_⟩)
      clear hmPack
      fsplit_wp (ds_elitist_loop1_wp hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi
        hDotNorm hDot4 hValCol hCoordReg hEncCache hCoordConj hMeta hCtx hbetaL hgLt hngNe
        hKindEl hgwPos hs4L0 ha2L0 hCacheL hg0N hg1N hgwEq hg0Lt1' hg1LeP' hPureOk hmU0 hQ)

#assert_std3 bwen_ds_elitist_group_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ElitistGroup
