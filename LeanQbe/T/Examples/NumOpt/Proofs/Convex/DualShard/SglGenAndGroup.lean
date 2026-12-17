/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SglGen
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.SglGenAndGroup`: Group Dispatcher WP Proof (`<= std3`)

Re-exports `bwen_ds_sgl_gen_eval_wp` from `SglGen` and proves `bwen_ds_group_eval_wp`
(`bwen_dual_shard.h`) with `0` `sorry` and `0` `maxHeartbeats` overrides.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGenAndGroup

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

public abbrev bwen_ds_sgl_gen_eval_wp := SglGen.bwen_ds_sgl_gen_eval_wp

private theorem wp_bind_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hm : P m) (h : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m :=
  h m hm

private theorem bwen_gkind_decode_cases {n : Nat} {k : BlockKind}
    (h : decodeBlockKind n = some k) :
    (n = 0 ∧ k = .bwen) ∨ (n = 1 ∧ k = .elitist) ∨ (n = 2 ∧ k = .groupSgl) := by
  unfold decodeBlockKind at h
  match n with
  | 0 => simp at h; exact Or.inl ⟨rfl, h.symm⟩
  | 1 => simp at h; exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
  | 2 => simp at h; exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
  | _ + 3 => simp at h

private c0_subexpr! dsGrpSglSub from bwen_ds_group_eval_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private theorem ds_grp_sgl_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr gwW g0Bv g1Bv : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec)
    (hCoordReg : Γ.Has "bwen_ds_coord_reg_hi" bwenDsCoordRegHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hSglPure : Γ.Has "bwen_ds_sgl_pure_eval" bwenDsSglPureEvalSpec)
    (hSglGen : Γ.Has "bwen_ds_sgl_gen_eval" bwenDsSglGenEvalSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hgLt : g.toNat < psEffNg ps) (hng0 : ps.nGroups ≠ 0#64)
    (hkd2 : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl)
    (hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true)
    (hgwNN : 0 ≤ f64ValRat (pb.gWws.getD g.toNat 0#64))
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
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
    wp Γ Q X (dsGrpSglSub probPtr g betaPtr thetaPtr outPtr gwW g0Bv g1Bv) mem := by
  unfold dsGrpSglSub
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
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [f64, f64, f64, i64])
        (fun (regHi, l2sqHi, _bn2, j, ()) =>
          g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat ∧
          (∀ c : Nat, g0Bv.toNat ≤ c → c < j.toNat →
            ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
          (f64IsFinite regHi = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
              rangeSum (p := P.p) g0Bv.toNat j.toNat
                (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regHi) ∧
          (f64IsFinite l2sqHi = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
              rangeSum (p := P.p) g0Bv.toNat j.toNat
                (fun c => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat l2sqHi))
        (fun (_, _, _, j, ()) => g1Bv.toNat - j.toNat)
        (fun Jl hJl => by
          sym => fsteps_nogrp; tactic =>
            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            exact ⟨Nat.le_refl _, by omega, fun _ h1 h2 => by omega,
              fun _ _ _ => by rw [rangeSum_empty, hz0]; decide,
              fun _ _ _ => by rw [rangeSum_empty, hz0]; decide⟩)
        (fun Jl xs hinvL ihL => ?_)
      rcases xs with ⟨regHi, l2sqHi, bn2, j, ⟨⟩⟩
      rcases hinvL with ⟨hjLo, hjHi, hColsL, hRegL, hL2L⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjLt : j.toNat < g1Bv.toNat := by assumption
            have hmPack : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
              array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
              simp only [hng0, ↓reduceIte]; exact sep_cast hmU (by ac_rfl)
            refine head_wp_call (vs := (probPtr, j, betaWs[j.toNat]'(by omega), ())) rfl
              (hValCol (probPtr, j, betaWs[j.toNat]'(by omega), ()) mem _ X ⟨ps, pb,
                array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R,
                sep_cast hmPack (by ac_rfl), hMeta, by omega,
                fun okV hokV => ?_⟩)
            clear hmPack
            cases okV
            · sym => fsteps_nogrp; tactic =>
                let outE : BwenDsOutStruct := { out0 with errCode := bwenErrPrimalInfeas }
                refine hFail outE ab0 _ (dsOutMetaEq_refl out0) hs4L0 ha2L0 rfl rfl rfl rfl ?_
                rw [dsAuxMem_eq_of_meta (out1 := outE) ab0 (dsOutMetaEq_refl out0)]
                dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                  BwenDsOutStruct.toWords, outE, bwenErrPrimalInfeas]; simp only [hng0, ↓reduceIte]
                framecalc
            sym =>
              fsteps_nogrp
              ftactic =>
                have ⟨hColM, hColB⟩ := hokV rfl
                rw [getElem_eq_getD betaWs 0#64 (by omega) rfl] at hColB
                have hmPack : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                  array64 thetaPtr thetaWs ⋆
                    BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
                  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                    BwenDsOutStruct.toWords
                  simp only [hng0, ↓reduceIte]; exact sep_cast hmU (by ac_rfl)
                refine head_wp_call (vs := (probPtr, j, betaWs[j.toNat]'(by omega), ())) rfl
                  (hCoordReg (probPtr, j, betaWs[j.toNat]'(by omega), ()) mem _ X ⟨ps, pb,
                    array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                    BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R,
                    sep_cast hmPack (by ac_rfl), hMeta, by omega,
                    hColM, by rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]; exact hColB.1,
                    fun cr hcr => ?_⟩)
                clear hmPack
                sym =>
                  fsteps_nogrp
                  fcall hAddHi; rename_i regNext hRegNext
                  fsteps_nogrp
                  fcall hMulHi; rename_i b2Hi hB2Hi
                  fsteps_nogrp
                  fcall hAddHi; rename_i l2Next hL2Next
                  fsteps_nogrp
                  · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
                  · tactic =>
                      have hj1 := bv64_add1_toNat j (by omega)
                      refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, fun c hc1 hc2 => ?_,
                        fun hRN P hVal => ?_, fun hLN P hVal => ?_⟩
                      · rw [hj1] at hc2
                        by_cases hlt : c < j.toNat
                        · exact hColsL c hc1 hlt
                        · have heq : c = j.toNat := by omega
                          subst heq; exact ⟨hColM, hColB⟩
                      · obtain ⟨hregF, hcrF, haddLe⟩ := hRegNext hRN
                        have hPp := hVal.2.1
                        have hStep := hcr hcrF P hVal (by omega)
                        rw [getElem_eq_getD betaWs 0#64 (by omega) rfl] at hStep
                        rw [hj1, rangeSum_step (p := P.p) (by omega) (by omega)]
                        have := hRegL hregF P hVal; grind
                      · obtain ⟨hl2F, hb2F, haddLe⟩ := hL2Next hLN
                        obtain ⟨_, _, hmulLe⟩ := hB2Hi hb2F
                        have hPp := hVal.2.1
                        rw [hj1, rangeSum_step (p := P.p) (by omega) (by omega)]
                        rw [getElem_eq_getD betaWs 0#64 (by omega) rfl] at hmulLe
                        have := hL2L hl2F P hVal; dsimp only [ratSq] at *; grind
        · -- Exit loop: `reg_hi += gw * sqrt_hi(l2sq_hi)`, store `partial_reg_hi`, call pure/gen
          fcall hSqrtHi; rename_i l2Norm hL2Norm
          fsteps_nogrp
          fcall hMulHi; rename_i gwL2 hGwL2
          fsteps_nogrp
          fcall hAddHi; rename_i regTot hRegTot
          fsteps_nogrp
          · ftactic =>
              have hjEq : j.toNat = g1Bv.toNat := by omega
              have hregTotF : f64IsFinite regTot = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hAllCols : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
                  ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64) :=
                fun c hc1 hc2 => hColsL c hc1 (by omega)
              have hRegTotBd : ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                ∀ hg : g.toNat < P.effNg,
                  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
                  ∃ s_g : Rat, 0 ≤ s_g ∧
                    rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) ≤
                      ratSq s_g ∧
                    P.blockPen ⟨g.toNat, hg⟩ β s_g ≤ f64ValRat regTot := by
                intro P hVal hg
                obtain ⟨hregF, hgwL2F, haddLe⟩ := hRegTot hregTotF
                obtain ⟨_, hl2NF, hmulLe⟩ := hGwL2 hgwL2F
                obtain ⟨hl2sqF, _, hl2NN, hl2Sq⟩ := hL2Norm hl2NF
                have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                have hngPos : ps.nGroups.toNat > 0 := by
                  have : ps.nGroups.toNat ≠ 0 := fun h => hng0 (BitVec.eq_of_toNat_eq h); omega
                have hG2 :=
                  hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by have := hVal.2.2.1; omega)
                have hkdP : P.gKind ⟨g.toNat, hg⟩ = .groupSgl := by
                  have h := (hG2.2 ⟨g.toNat, hg⟩).1
                  rw [hkd2] at h; unfold bwenKindGroupSgl at h
                  rcases bwen_gkind_decode_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                  · omega
                  · omega
                  · exact h2
                have hgwP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
                  rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2
                have hbase := hRegL hregF P hVal
                have hl2b := hL2L hl2sqF P hVal
                rw [hjEq, hg0N, hg1N, hg0Eq, hg1Eq] at hbase hl2b
                rw [hgwP] at hmulLe
                refine ⟨f64ValRat l2Norm, hl2NN, Rat.le_trans hl2b hl2Sq, ?_⟩
                unfold UnifiedProb.blockPen; simp only [hkdP]; grind
              let out1 : BwenDsOutStruct :=
                { out0 with partial_reg_hi := regTot, screenedCount := 0#64 }
              refine wp_bind_mem (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                array64 thetaPtr thetaWs ⋆
                  BwenDsOutMem outPtr out1 ⋆ DsAuxMem out0 ab0 ⋆ R)
                (by dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                      BwenDsOutStruct.toWords, out1]; simp only [hng0, ↓reduceIte]; framecalc)
                fun m1 hm1 => ?_
              refine head_wp_call (vs := (probPtr, g0Bv, g1Bv, ())) rfl
                (hPure (probPtr, g0Bv, g1Bv, ()) m1 _ X ⟨ps, pb,
                  array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                  BwenDsOutMem outPtr out1 ⋆ DsAuxMem out0 ab0 ⋆ R,
                  sep_cast hm1 (by ac_rfl), hMeta, by omega, hg1LeP',
                  fun isPure _ => ?_⟩)
              cases isPure
              · -- `bwen_ds_sgl_gen_eval`
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (probPtr, g, betaPtr, thetaPtr, bn2, outPtr, ())) rfl
                      (hSglGen (probPtr, g, betaPtr, thetaPtr, bn2, outPtr, ()) m1 _ X
                        ⟨ps, pb, betaWs, thetaWs, out1, ab0, R, hm1, hMeta, hCtx, hbetaL,
                         hgLt, hng0, hkd2, fun c hc1 hc2 => hAllCols c (by omega) (by omega),
                         hs4L0, ha2L0, hCacheL,
                         fun ok out2 ab2 m2 hme2 hreg2 hs4' ha2' hv1' hv2' hcn' hscr' hm2 hok => by
                           sym => fsteps; tactic =>
                             refine hQ ok out2 ab2 m2 hme2 hs4' ha2' hv1' hv2' hcn' hscr' hm2 fun
                               hokT => ?_
                             obtain ⟨hconjF, hX, hBlk⟩ := hok hokT
                             refine ⟨fun c hc1 hc2 =>
                               let h1 := hAllCols c (by omega) (by omega)
                               ⟨h1.1, hX c hc1 hc2, h1.2⟩, fun P hVal hg => ?_⟩
                             exact ⟨hconjF, hreg2.symm ▸ hregTotF, hBlk P hVal hg,
                               hreg2.symm ▸ hRegTotBd P hVal hg⟩⟩)
              · -- `bwen_ds_sgl_pure_eval`
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (probPtr, g0Bv, g1Bv, gwW, thetaPtr, outPtr, ())) rfl
                      (hSglPure (probPtr, g0Bv, g1Bv, gwW, thetaPtr, outPtr, ()) _ _ X
                        ⟨ps, pb, thetaWs, out1, ab0, array64 betaPtr betaWs ⋆ R,
                         sep_cast hm1 (by ac_rfl), hMeta, hCtx, hg0Lt1', hg1LeP',
                         fun c hc1 hc2 => (hAllCols c hc1 hc2).1, hgwEq ▸ hgwF, hgwEq ▸ hgwNN,
                         hs4L0, ha2L0, hCacheL,
                         fun ok out2 ab2 m2 hme2 hreg2 hs4' ha2' hv1' hv2' hcn' hscr' hm2 hok => by
                           sym => fsteps; tactic =>
                             refine hQ ok out2 ab2 m2 hme2 hs4' ha2' hv1' hv2' hcn' hscr'
                               (sep_cast hm2 (by ac_rfl)) fun hokT => ?_
                             obtain ⟨hconj0, hX, hBlk⟩ := hok hokT
                             refine ⟨fun c hc1 hc2 =>
                               let h1 := hAllCols c (by omega) (by omega)
                               ⟨h1.1, hX c (by omega) (by omega), h1.2⟩, fun P hVal hg => ?_⟩
                             have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                             have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                             have hngPos : ps.nGroups.toNat > 0 := by
                               have : ps.nGroups.toNat ≠ 0 := fun h =>
                                 hng0 (BitVec.eq_of_toNat_eq h); omega
                             have hG2 :=
                               hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                 (by have := hVal.2.2.1; omega)
                             have hkdP : P.gKind ⟨g.toNat, hg⟩ = .groupSgl := by
                               have h := (hG2.2 ⟨g.toNat, hg⟩).1
                               rw [hkd2] at h; unfold bwenKindGroupSgl at h
                               rcases bwen_gkind_decode_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                               · omega
                               · omega
                               · exact h2
                             have hgwP : P.gWeight ⟨g.toNat, hg⟩ = f64ValRat gwW := by
                               rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2.symm
                             refine ⟨by rw [hconj0]; exact f64IsFinite_zero,
                               hreg2.symm ▸ hregTotF, ?_, hreg2.symm ▸ hRegTotBd P hVal hg⟩
                             rw [hconj0, f64ValRat_zero]
                             exact hBlk P hVal ⟨g.toNat, hg⟩ (hg0Eq.symm.trans hg0N.symm)
                               (hg1Eq.symm.trans hg1N.symm) hkdP hgwP⟩)
          · tactic =>
              let outE : BwenDsOutStruct := { out0 with errCode := bwenErrPrimalNonfin }
              refine hFail outE ab0 _ (dsOutMetaEq_refl out0) hs4L0 ha2L0 rfl rfl rfl rfl ?_
              rw [dsAuxMem_eq_of_meta (out1 := outE) ab0 (dsOutMetaEq_refl out0)]
              dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                BwenDsOutStruct.toWords, outE, bwenErrPrimalNonfin]; simp only [hng0, ↓reduceIte]
              framecalc

/-! ## 3. `bwen_ds_group_eval_wp` -/

public theorem bwen_ds_group_eval_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec)
    (hCoordReg : Γ.Has "bwen_ds_coord_reg_hi" bwenDsCoordRegHiSpec)
    (hPure : Γ.Has "bwen_ds_group_is_pure" bwenDsGroupIsPureSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hElitist : Γ.Has "bwen_ds_elitist_group_eval" bwenDsElitistGroupEvalSpec)
    (hSglPure : Γ.Has "bwen_ds_sgl_pure_eval" bwenDsSglPureEvalSpec)
    (hSglGen : Γ.Has "bwen_ds_sgl_gen_eval" bwenDsSglGenEvalSpec) :
    ∀ xs m Q X, bwenDsGroupEvalSpec xs m Q X →
      Func.wp Γ bwen_ds_group_eval_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL, hgLt, hscr0,
     hs4L0, ha2L0, hCacheL, hQ⟩
  unfold Func.wp bwen_ds_group_eval_body
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hGrpBds := psGrp_bounds_of_meta hMeta hgLt
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  -- Split on `ps.nGroups = 0#64` cleanly!
  by_cases hng0 : ps.nGroups = 0#64
  · have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
      unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
      have hEmp : (if ps.nGroups = 0#64 then emp
          else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
               array64 ps.pGroupW pb.gWws) = emp := by simp [hng0]
      rw [hEmp, sep_emp] at hm; exact sep_cast hm (by ac_rfl)
    clear hm
    sym =>
      fsteps
      ftactic =>
        have hmPack : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
            BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
          unfold ProbMem BwenProbMem BwenProbStruct.toWords
          have hEmp : (if ps.nGroups = 0#64 then emp
              else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                   array64 ps.pGroupW pb.gWws) = emp := by simp [hng0]
          rw [hEmp, sep_emp]; exact sep_cast hmU (by ac_rfl)
        clear hmU
        refine head_wp_call (vs := (probPtr, 0#64, ps.p, betaPtr, thetaPtr, outPtr, ())) rfl
          (hBwenSlice (probPtr, 0#64, ps.p, betaPtr, thetaPtr, outPtr, ()) mem _ X
            ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hmPack, hMeta, hCtx, hbetaL,
             Nat.zero_le _, Nat.le_refl _, hs4L0, ha2L0, hCacheL,
             fun hne => absurd hscr0 hne,
               fun ok out' ab' m' hme hs4' ha2' hv1' hv2' hcn' _ hm' hok => ?_⟩)
        sym =>
          fsteps
          tactic =>
            have hm'0 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr out' ⋆ DsAuxMem out' { ab' with scrBs := ab0.scrBs } ⋆
                  R) m' := by
              have h0' : out'.pScreenOut = 0#64 := hme.2.2.2.2.2.2.2.2.1.trans hscr0
              unfold DsAuxMem at hm' ⊢; simp only [h0', ↓reduceIte] at hm' ⊢; exact hm'
            refine hQ ok out' { ab' with scrBs :=
              ab0.scrBs } m' hme hs4' ha2' hv1' hv2' hcn' rfl hm'0
              fun hokT => ?_
            obtain ⟨_, _, hCols, hSlice⟩ := hok hokT
            have hng0Nat : ps.nGroups.toNat = 0 := by rw [hng0]; rfl
            have hstart : psGrpStart ps pb g.toNat = 0 := by unfold psGrpStart; simp [hng0Nat]
            have hend : psGrpEnd ps pb g.toNat = ps.p.toNat := by unfold psGrpEnd; simp [hng0Nat]
            refine ⟨fun c hc1 hc2 => hCols c (by change 0 ≤ c; rw [hstart] at hc1; exact hc1)
              (by rw [hend] at hc2; exact hc2), fun P hVal hg => ?_⟩
            obtain ⟨hconjF, hregF, ⟨cVec, hbdC, hsumC⟩, hregB⟩ := hSlice P hVal
            have hg0Eq : P.g0 ⟨g.toNat, hg⟩ = 0 := by
              rw [← psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩, hstart]
            have hg1Eq : P.g1 ⟨g.toNat, hg⟩ = P.p := by
              rw [← psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩, hend, hVal.2.1]
            have hkd0 : P.gKind ⟨g.toNat, hg⟩ = .bwen := by
              have hP0 :=
                hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by have := hVal.2.2.1; omega)
              unfold UnifiedProb.gKind; simp [hP0]
            have hcb : P.BlockConjBound ⟨g.toNat, hg⟩
                (P.xtVec (fun i =>
                  f64ValRat (thetaWs.getD i.val 0#64))) (f64ValRat out'.partial_conj_hi) := by
              have := P.blockConj_bwen ⟨g.toNat, hg⟩ _ cVec (Or.inl hkd0)
                (fun c h1 h2 z hl hh => hbdC c (by change 0 ≤ c.val; omega)
                  (by rw [hVal.2.1]; exact c.isLt) z hl hh)
              have hUp : rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) cVec =
                  rangeSum (0#64).toNat ps.p.toNat cVec := by
                rw [hg0Eq, hg1Eq, hVal.2.1]; rfl
              exact blockConjBound_mono this (hUp ▸ hsumC)
            let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
            let sg : Rat :=
              rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) + 1
            have hsqNN :=
              rangeSum_nonneg (p := P.p) (g0 := P.g0 ⟨g.toNat, hg⟩) (g1 := P.g1 ⟨g.toNat, hg⟩)
              (f := fun c => ratSq (β c)) (fun c _ _ => ratSq_nonneg (β c))
            have hRegEq : rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c =>
              P.penCoord c (β c)) =
                rangeSum (0#64).toNat ps.p.toNat (fun c => P.penCoord c (β c)) := by
              rw [hg0Eq, hg1Eq, hVal.2.1]; rfl
            exact ⟨hconjF, hregF, hcb, sg, by dsimp only [sg]; grind,
              by let s := rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c))
                 change s ≤ ratSq (s + 1)
                 have h1 := Rat.mul_nonneg hsqNN hsqNN
                 have h3 : ratSq (s + 1) = s * s + 2 * s + 1 := by
                   unfold ratSq; rw [Rat.add_mul, Rat.mul_add, Rat.mul_add]; grind
                 rw [h3]; have hsnn : 0 ≤ s := hsqNN; grind,
              by unfold UnifiedProb.blockPen; simp only [hkd0]; exact hRegEq ▸ hregB⟩
  · -- `ps.nGroups ≠ 0#64`
    have hngPos : ps.nGroups.toNat > 0 := by
      have : ps.nGroups.toNat ≠ 0 := fun h => hng0 (BitVec.eq_of_toNat_eq h); omega
    have hF0 : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (by omega)
    have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hngPos
    have hgLtN : g.toNat < ps.nGroups.toNat := by
      unfold psEffNg at hgLt; simp only [hF0, Bool.false_eq_true, ↓reduceIte] at hgLt; exact hgLt
    have hgpL := hG.2.2.2.1; have hgkL := hG.2.2.2.2.1; have hgwL := hG.2.2.2.2.2.1
    have hgInfo := hG.2.2.2.2.2.2.2.2 ⟨g.toNat, hgLtN⟩
    have hg0Lt1 := hgInfo.1; have hg1LeP := hgInfo.2.1
    have hkdLe2 : (pb.gKindWs.getD g.toNat 0#32).toNat ≤ 2 := by
      have h := hgInfo.2.2.1
      match hkd : (pb.gKindWs.getD g.toNat 0#32).toNat with
      | 0 | 1 | 2 => omega
      | _ + 3 => rw [hkd] at h; simp [decodeBlockKind] at h
    have hgwF := hgInfo.2.2.2.1; have hgwNN := hgInfo.2.2.2.2
    let g0Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat]'(by omega))
    let g1Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat + 1]'(by omega))
    let gwW := pb.gWws[g.toNat]'(by omega)
    let kdW := pb.gKindWs[g.toNat]'(by omega)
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
    have hg0Lt1' : g0Bv.toNat < g1Bv.toNat := by
      rw [hg0N, hg1N]; unfold psGrpStart psGrpEnd; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
      exact hg0Lt1
    have hg1LeP' : g1Bv.toNat ≤ ps.p.toNat := by
      rw [hg1N]; unfold psGrpEnd; simp only [hF0, Bool.false_eq_true, ↓reduceIte]; exact hg1LeP
    have hgwEq : gwW = pb.gWws.getD g.toNat 0#64 := getElem_eq_getD _ 0#64 (by omega) rfl
    have hkdEq : kdW = pb.gKindWs.getD g.toNat 0#32 := getElem_eq_getD _ 0#32 (by omega) rfl
    have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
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
        DsAuxMem out0 ab0 ⋆ R) mem := by
      unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords at hm
      simp only [hng0, ↓reduceIte] at hm; exact sep_cast hm (by ac_rfl)
    -- Dispatch: `kd == 0 || gw == 0` -> `bwen_ds_bwen_slice_eval`; `kd == 1` -> `elitist`; `kd ==
    -- 2` -> `sgl`
    have hBwenDispatch : (kdW = 0#32 ∨ f64ValRat gwW = 0) →
        wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs :=
          [.bool]) "bwen_ds_bwen_slice_eval"
          (Arg.var probPtr, Arg.var g0Bv, Arg.var g1Bv, Arg.var betaPtr, Arg.var thetaPtr,
            Arg.var outPtr, ())
          fun p => Expr.ret (Arg.var p.fst, ())) mem := by
      intro hCond
      refine head_wp_call (vs := (probPtr, g0Bv, g1Bv, betaPtr, thetaPtr, outPtr, ())) rfl
        (hBwenSlice (probPtr, g0Bv, g1Bv, betaPtr, thetaPtr, outPtr, ()) mem _ X
          ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL,
           by omega, hg1LeP', hs4L0, ha2L0, hCacheL,
           fun hne => absurd hscr0 hne, fun ok out' ab' m' hme hs4' ha2' hv1' hv2' hcn' _ hm' hok =>
             ?_⟩)
      sym =>
        fsteps
        tactic =>
          have hm'0 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
              BwenDsOutMem outPtr out' ⋆ DsAuxMem out' { ab' with scrBs := ab0.scrBs } ⋆ R) m' := by
            have h0' : out'.pScreenOut = 0#64 := hme.2.2.2.2.2.2.2.2.1.trans hscr0
            unfold DsAuxMem at hm' ⊢; simp only [h0', ↓reduceIte] at hm' ⊢; exact hm'
          refine hQ ok out' { ab' with scrBs := ab0.scrBs } m' hme hs4' ha2' hv1' hv2' hcn' rfl hm'0
            fun hokT => ?_
          obtain ⟨_, _, hCols, hSlice⟩ := hok hokT
          refine ⟨fun c hc1 hc2 => hCols c (by omega) (by omega), fun P hVal hg => ?_⟩
          obtain ⟨hconjF, hregF, ⟨cVec, hbdC, hsumC⟩, hregB⟩ := hSlice P hVal
          have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
          have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
          have hG2 :=
            hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by have := hVal.2.2.1; omega)
          rw [hg0N, hg1N, hg0Eq, hg1Eq] at hregB hsumC hbdC
          have hgwP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
            rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2
          have hcb : P.BlockConjBound ⟨g.toNat, hg⟩
              (P.xtVec (fun i =>
                f64ValRat (thetaWs.getD i.val 0#64))) (f64ValRat out'.partial_conj_hi) := by
            rcases hCond with hkd0 | hgw0
            · have hkP : P.gKind ⟨g.toNat, hg⟩ = .bwen := by
                have h := (hG2.2 ⟨g.toNat, hg⟩).1
                rw [← hkdEq, hkd0] at h
                rcases bwen_gkind_decode_cases h with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                · exact h0
                · simp at h1
                · simp at h2
              exact blockConjBound_mono (P.blockConj_bwen ⟨g.toNat,
                hg⟩ _ cVec (Or.inl hkP) hbdC) hsumC
            · exact blockConjBound_mono (P.blockConj_bwen ⟨g.toNat,
                hg⟩ _ cVec (Or.inr (hgwP.symm.trans hgw0)) hbdC) hsumC
          let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
          let sg : Rat :=
            rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c)) + 1
          have hsqNN :=
            rangeSum_nonneg (p := P.p) (g0 := P.g0 ⟨g.toNat, hg⟩) (g1 := P.g1 ⟨g.toNat, hg⟩)
            (f := fun c => ratSq (β c)) (fun c _ _ => ratSq_nonneg (β c))
          refine ⟨hconjF, hregF, hcb, sg, by dsimp only [sg]; grind,
            by let s := rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (β c))
               change s ≤ ratSq (s + 1); have h1 := Rat.mul_nonneg hsqNN hsqNN
               have h3 : ratSq (s + 1) = s * s + 2 * s + 1 := by
                 unfold ratSq; rw [Rat.add_mul, Rat.mul_add, Rat.mul_add]; grind
               rw [h3]; have hsnn : 0 ≤ s := hsqNN; grind, ?_⟩
          rcases hCond with hkd0 | hgw0
          · have hkP : P.gKind ⟨g.toNat, hg⟩ = .bwen := by
              have h := (hG2.2 ⟨g.toNat, hg⟩).1
              rw [← hkdEq, hkd0] at h
              rcases bwen_gkind_decode_cases h with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
              · exact h0
              · simp at h1
              · simp at h2
            unfold UnifiedProb.blockPen; simp only [hkP]; exact hregB
          · have hw0 : P.gWeight ⟨g.toNat, hg⟩ = 0 := hgwP.symm.trans hgw0
            unfold UnifiedProb.blockPen; cases P.gKind ⟨g.toNat, hg⟩ <;> simp [hw0] <;> grind
    clear hm
    -- Step `kd`, `gw`, `g0`, `g1` via `wp_join_group`, then dispatch with `fsteps_nogrp`!
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i32]) (fun (v, ()) m' => m' = mem ∧ v = kdW)
          (fun _ (v, ()) m' ⟨hm', hv⟩ => by
            subst m'; subst v
            refine wp_join_group (ts := [f64]) (fun (v, ()) m' => m' = mem ∧ v = gwW)
              (fun _ (v, ()) m' ⟨hm', hv⟩ => by
                subst m'; subst v
                refine wp_join_group (ts := [i64]) (fun (v, ()) m' => m' = mem ∧ v = g0Bv)
                  (fun _ (v, ()) m' ⟨hm', hv⟩ => by
                    subst m'; subst v
                    refine wp_join_group (ts := [i64]) (fun (v, ()) m' => m' = mem ∧ v = g1Bv)
                      (fun _ (v, ()) m' ⟨hm', hv⟩ => by
                        subst m'; subst v
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := []) (fun _ m' => m' = mem ∧
                              (kdW = 0#32 ∨ f64ValRat gwW = 0))
                              (fun _ _ m' ⟨hm', hCond⟩ => by
                                subst m'
                                exact hBwenDispatch hCond)
                              (fun Jbw hJbw => by
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact ⟨rfl, Or.inl (by assumption)⟩
                                  · tactic =>
                                      exact ⟨rfl,
                                        Or.inr
                                          ((fcmpLeaf_eq_zero_iff (hgwEq ▸ hgwF)).mp
                                            (by assumption))⟩
                                  · ftactic =>
                                      have hmPack : (ProbMem probPtr ps pb ⋆
                                        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                                          BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆
                                            R) mem := by
                                        unfold ProbMem BwenProbMem BwenProbStruct.toWords
                                          BwenDsOutMem BwenDsOutStruct.toWords
                                        simp only [hng0, ↓reduceIte]; exact sep_cast hmU (by ac_rfl)
                                      clear hmU
                                      have hgwPos : 0 < f64ValRat (pb.gWws.getD g.toNat 0#64) := by
                                        by_cases h0 : f64ValRat (pb.gWws.getD g.toNat 0#64) = 0
                                        · exfalso
                                          have heq := (fcmpLeaf_eq_zero_iff hgwF).mpr h0
                                          rw [← hgwEq] at heq
                                          have hf : fcmpLeaf .eq .d gwW 0#64 = false := by
                                            assumption
                                          exact Bool.false_ne_true (hf.symm.trans heq)
                                        · grind
                                      have hkd1 : (pb.gKindWs.getD g.toNat 0#32).toNat =
                                        bwenKindElitist := by
                                        rw [← hkdEq, show kdW = 1#32 from by assumption]; rfl
                                      refine head_wp_call (vs :=
                                        (probPtr, g, betaPtr, thetaPtr, outPtr, ())) rfl
                                        (hElitist (probPtr, g, betaPtr, thetaPtr, outPtr,
                                          ()) mem _ X
                                          ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hmPack, hMeta,
                                            hCtx, hbetaL,
                                           hgLt, hng0, hkd1, hgwPos, hs4L0, ha2L0, hCacheL,
                                           fun ok out' ab' m' hme hs4' ha2' hv1' hv2' hcn' hscr' hm'
                                             hok => by
                                             sym => fsteps
                                                    tactic =>
                                                      exact hQ ok out' ab' m' hme hs4' ha2' hv1'
                                                        hv2' hcn' hscr' hm' hok⟩)
                                  · ftactic =>
                                      have hkd2 : (pb.gKindWs.getD g.toNat 0#32).toNat =
                                        bwenKindGroupSgl := by
                                        have hne0 : kdW ≠ 0#32 := by assumption
                                        have hne1 : kdW ≠ 1#32 := by assumption
                                        have h0 : kdW.toNat ≠ 0 := fun h =>
                                          hne0 (BitVec.eq_of_toNat_eq h)
                                        have h1 : kdW.toNat ≠ 1 := fun h =>
                                          hne1 (BitVec.eq_of_toNat_eq h)
                                        rw [← hkdEq] at hkdLe2 ⊢; unfold bwenKindGroupSgl; omega
                                      fsplit_wp
                                        (ds_grp_sgl_wp hAddHi hMulHi hSqrtHi hValCol hCoordReg hPure
                                        hSglPure hSglGen hMeta hCtx hbetaL hgLt hng0 hkd2 hgwF hgwNN
                                          hgwEq
                                        hg0N hg1N hg0Lt1' hg1LeP' hs4L0 ha2L0 hCacheL hmU hQ)))
                      (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
                  (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
              (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
          (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)

#assert_std3 bwen_ds_sgl_gen_eval_wp
#assert_std3 bwen_ds_group_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGenAndGroup
