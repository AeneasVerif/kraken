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
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.SglGenBr2`: General Group-SGL Branch-2 (`bnorm2 =
  0`) WP Proof (`<= std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGenBr2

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
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem bwen_gkind_decode_cases {n : Nat} {k : BlockKind}
    (h : decodeBlockKind n = some k) :
    (n = 0 ∧ k = .bwen) ∨ (n = 1 ∧ k = .elitist) ∨ (n = 2 ∧ k = .groupSgl) := by
  unfold decodeBlockKind at h
  match n with
  | 0 => simp at h; exact Or.inl ⟨rfl, h.symm⟩
  | 1 => simp at h; exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
  | 2 => simp at h; exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
  | _ + 3 => simp at h

private theorem finSum_eq_of_dim {m1 m2 : Nat} (hm : m1 = m2)
    (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat)
    (hall : ∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) :
    finSum f1 = finSum f2 := by
  subst hm; exact finSum_congr fun i => hall i.val i.isLt i.isLt

public section

c0_subexpr! dsSglGenMainSub from bwen_ds_sgl_gen_eval_body at
  [to_group, body 0, to_group, body 0, to_group, body 0]

c0_subexpr! dsSglGenBr2Sub from dsSglGenMainSub at
  [to_group, entry, to_jnz, jnzF]

end

private c0_subexpr! dsSglGenBr2LoopBSub from dsSglGenBr2Sub at
  [to_group, body 0, to_jnz, jnzF, after_call "f64_sqrt_hi",
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

private theorem ds_sgl_gen_br2_loopb_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jif : Cont [f64, i64]} {probPtr g betaPtr thetaPtr outPtr g0Bv g1Bv gwW scTry : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hngNe : ps.nGroups ≠ 0#64) (hKindSgl : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl)
    (hColsM : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hmeL : DsOutMetaEq outL out0) (hregL : outL.partial_reg_hi = out0.partial_reg_hi)
    (hs4L : abL.s4Ws.length = 4) (ha2L : abL.a2Ws.length = 4)
    (hv1L : abL.vloWs.length = ab0.vloWs.length) (hv2L : abL.vhiWs.length = ab0.vhiWs.length)
    (hcnL : abL.cnWs.length = ab0.cnWs.length) (hscrEq : abL.scrBs = ab0.scrBs)
    (hmL : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL)
    (hJif : ∀ (outZ : BwenDsOutStruct) (abZ : DsAuxBufs) (jZ : BitVec 64) (mZ : Mem 64),
      DsOutMetaEq outZ out0 → outZ.partial_reg_hi = out0.partial_reg_hi →
      abZ.s4Ws.length = 4 → abZ.a2Ws.length = 4 →
      abZ.vloWs.length = ab0.vloWs.length → abZ.vhiWs.length = ab0.vhiWs.length →
      abZ.cnWs.length = ab0.cnWs.length → abZ.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr outZ ⋆ DsAuxMem out0 abZ ⋆ R) mZ → Jif (0#64, jZ, ()) mZ)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      (ok = true → f64IsFinite out'.partial_conj_hi = true ∧
        (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
          ValidatedColX pb ps.n.toNat c) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          P.BlockConjBound ⟨g.toNat, hg⟩
            (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
            (f64ValRat out'.partial_conj_hi)) → Q (ok, ()) m') :
    wp Γ Q X (dsSglGenBr2LoopBSub probPtr thetaPtr outPtr ps.n g0Bv g1Bv gwW
      out0.pS4 out0.pA2_4 (Jif, ()) scTry) mL := by
  unfold dsSglGenBr2LoopBSub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' → Q (false, ()) m' :=
    fun out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' =>
      hQ false out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  refine wp_loop_inv (ts := [i64, f64, f64])
    (fun (j2, usqC, h2T, ()) m2 =>
      g0Bv.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1Bv.toNat ∧
      (∀ c : Nat, g0Bv.toNat ≤ c → c < j2.toNat → ValidatedColX pb ps.n.toNat c) ∧
      (f64IsFinite usqC = true → f64IsFinite h2T = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∃ uVec cVec : RVec P.p,
            rangeSum g0Bv.toNat j2.toNat (fun c => ratSq (uVec c)) ≤ f64ValRat usqC ∧
            rangeSum g0Bv.toNat j2.toNat cVec ≤ f64ValRat h2T ∧
            ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j2.toNat →
              ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
                  P.penCoord c z + cVec c) ∧
      ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
        DsOutMetaEq out2 out0 ∧ out2.partial_reg_hi = out0.partial_reg_hi ∧
        ab2.s4Ws.length = 4 ∧ ab2.a2Ws.length = 4 ∧
        ab2.vloWs.length = ab0.vloWs.length ∧ ab2.vhiWs.length = ab0.vhiWs.length ∧
        ab2.cnWs.length = ab0.cnWs.length ∧ ab2.scrBs = ab0.scrBs ∧
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2)
    (fun (j2, _, _, ()) _ => g1Bv.toNat - j2.toNat)
    (fun Jb hJb => by
      sym => fsteps_nogrp; tactic =>
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        exact ⟨Nat.le_refl _, by omega, fun _ h1 h2 => by omega,
          fun _ _ P _ => ⟨fun _ => 0, fun _ => 0,
            by rw [rangeSum_empty, hz0]; decide,
            by rw [rangeSum_empty, hz0]; decide,
            fun _ h1 h2 => by omega⟩,
          outL, abL, hmeL, hregL, hs4L, ha2L, hv1L, hv2L, hcnL, hscrEq, hmL⟩)
    (fun Jb (j2, usqC, h2T, ()) m2 hinvB ihB => ?_)
  clear hmL
  rcases hinvB with ⟨hj2Lo, hj2Hi, hXdone2, hTryInv, out2, ab2, hme2, hreg2,
    hs4L2, ha2L2, hv1L2, hv2L2, hcnL2, hscrEq2, hm2⟩
  obtain ⟨RprobB, hm2P⟩ : ∃ RprobB : Mem 64 → Prop,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ RprobB) m2 := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm2
    exact ⟨_, by framecalc⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hm2P RprobB
        have hj2Lt : j2.toNat < g1Bv.toNat := by assumption
        have hmD1 : (cell64 out0.pS4 (ab2.s4Ws.getD 0 0#64) ⋆
            cell64 out0.pA2_4 (ab2.a2Ws.getD 0 0#64) ⋆
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
             BwenDsOutMem outPtr out2 ⋆
             array64 (out0.pS4 + 8#64) (ab2.s4Ws.drop 1) ⋆
             array64 (out0.pA2_4 + 8#64) (ab2.a2Ws.drop 1) ⋆
             (if out0.pCacheVlo = 0#64 then emp
              else array64 out0.pCacheVlo ab2.vloWs ⋆ array64 out0.pCacheVhi ab2.vhiWs ⋆
                   array64 out0.pCacheCn ab2.cnWs) ⋆
             (if out0.pScreenOut = 0#64 then emp
              else array (t := i8) out0.pScreenOut ab2.scrBs) ⋆ R)) m2 := by
          unfold DsAuxMem at hm2
          rw [array64_split_head (by omega : 1 ≤ ab2.s4Ws.length),
              array64_split_head (by omega : 1 ≤ ab2.a2Ws.length)] at hm2
          exact sep_cast hm2 (by ac_rfl)
        clear hm2
        refine head_wp_call
          (vs := (ps.pX + j2 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())) rfl
          (hDotNorm (ps.pX + j2 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ()) m2 _ X
            ⟨(pb.xWs.drop (j2.toNat * ps.n.toNat)).take ps.n.toNat,
             thetaWs, ab2.s4Ws.getD 0 0#64, ab2.a2Ws.getD 0 0#64, _, hmD1,
             fun mR hmR =>
               ⟨probMem_col1_slice_meta (R := array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                  BwenDsOutMem outPtr out2 ⋆ array64 (out0.pS4 + 8#64) (ab2.s4Ws.drop 1) ⋆
                  array64 (out0.pA2_4 + 8#64) (ab2.a2Ws.drop 1) ⋆
                  (if out0.pCacheVlo = 0#64 then emp
                   else array64 out0.pCacheVlo ab2.vloWs ⋆ array64 out0.pCacheVhi ab2.vhiWs ⋆
                        array64 out0.pCacheCn ab2.cnWs) ⋆
                  (if out0.pScreenOut = 0#64 then emp
                   else array (t := i8) out0.pScreenOut ab2.scrBs) ⋆ R)
                  (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenDsOutMem outPtr out2 ⋆
                  array64 (out0.pS4 + 8#64) (ab2.s4Ws.drop 1) ⋆
                  array64 (out0.pA2_4 + 8#64) (ab2.a2Ws.drop 1) ⋆
                  (if out0.pCacheVlo = 0#64 then emp
                   else array64 out0.pCacheVlo ab2.vloWs ⋆ array64 out0.pCacheVhi ab2.vhiWs ⋆
                        array64 out0.pCacheCn ab2.cnWs) ⋆
                  (if out0.pScreenOut = 0#64 then emp
                   else array (t := i8) out0.pScreenOut ab2.scrBs) ⋆ R,
                 sep_cast hmR (by ac_rfl)⟩⟩,
             by have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                have h1 : (j2.toNat + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                  Nat.mul_le_mul_right ps.n.toNat (by omega)
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1
                simp [List.length_take, List.length_drop]; omega,
             hthL, hn58, fun ok1 s0 a2_0 mD hmD' hok1 => ?_⟩)
        clear hmD1
        let s4' := ab2.s4Ws.set 0 s0
        let a2' := ab2.a2Ws.set 0 a2_0
        have hs4' : s4'.length = 4 := by simp [s4', hs4L2]
        have ha2' : a2'.length = 4 := by simp [a2', ha2L2]
        let abD : DsAuxBufs := { ab2 with s4Ws := s4', a2Ws := a2' }
        have hmDFull : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
            DsAuxMem out0 abD ⋆ R) mD := by
          unfold DsAuxMem; dsimp only [abD, s4', a2']
          rw [← array64_join_head (by omega : 1 ≤ ab2.s4Ws.length),
              ← array64_join_head (by omega : 1 ≤ ab2.a2Ws.length)]
          exact sep_cast hmD' (by ac_rfl)
        clear hmD'
        cases ok1
        · have hmDU : (array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi,
              out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi, out2.ct_hi, out2.eta_n,
              out2.partial_conj_hi, out2.partial_reg_hi, out2.pS4, out2.pA2_4,
              out2.pCacheVlo, out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut,
              out2.screenBase, out2.certified, out2.screenedCount, out2.errCode] ⋆
              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
               DsAuxMem out0 abD ⋆ R)) mD := by
            unfold BwenDsOutMem BwenDsOutStruct.toWords at hmDFull
            exact sep_cast hmDFull (by ac_rfl)
          clear hmDFull
          sym => fsteps_nogrp; tactic =>
            let outE : BwenDsOutStruct := { out2 with errCode := bwenErrDualNonfin }
            refine hFail outE abD _ hme2 hreg2 hs4' ha2' hv1L2 hv2L2 hcnL2 hscrEq2 ?_
            rw [dsAuxMem_eq_of_meta (out1 := outE) abD hme2]
            dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE, bwenErrDualNonfin]
            framecalc
        have hdn := dsColDotNormOk_of_dot1 (hok1 rfl)
        have hmEnc : (BwenDsOutMem outPtr out2 ⋆
            (if out2.pCacheVlo = 0#64 then emp
             else array64 out2.pCacheVlo abD.vloWs ⋆ array64 out2.pCacheVhi abD.vhiWs ⋆
                  array64 out2.pCacheCn abD.cnWs) ⋆
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
             array64 out0.pS4 abD.s4Ws ⋆ array64 out0.pA2_4 abD.a2Ws ⋆
             (if out0.pScreenOut = 0#64 then emp
              else array (t := i8) out0.pScreenOut abD.scrBs) ⋆ R)) mD := by
          unfold DsAuxMem at hmDFull
          rw [← hme2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.2.1] at hmDFull
          exact sep_cast hmDFull (by ac_rfl)
        clear hmDFull
        sym =>
          fsteps_nogrp
          ftactic =>
            have hs0Eq : abD.s4Ws[0]'(by dsimp only [abD]; omega) = s0 := by
              dsimp only [abD, s4']; simp
            have ha0Eq : abD.a2Ws[0]'(by dsimp only [abD]; omega) = a2_0 := by
              dsimp only [abD, a2']; simp
            refine head_wp_call
              (vs := (abD.s4Ws[0]'(by dsimp only [abD]; omega),
                abD.a2Ws[0]'(by dsimp only [abD]; omega), j2, outPtr, ())) rfl
              (hEncCache (abD.s4Ws[0]'(by dsimp only [abD]; omega),
                abD.a2Ws[0]'(by dsimp only [abD]; omega), j2, outPtr, ()) mD _ X
                ⟨out2, abD.vloWs, abD.vhiWs, abD.cnWs, _, hmEnc,
                 fun hne => by
                   have h := hCacheL (fun h0 => hne (hme2.2.2.2.2.2.1.trans h0))
                   dsimp only [abD]; omega,
                 fun okE out3 vlo' vhi' cn' m3 hme3 hreg3' hv1' hv2' hcn' hm3 hokE => ?_⟩)
            rw [hs0Eq, ha0Eq] at hokE
            clear hmEnc
            have hme30 : DsOutMetaEq out3 out0 := dsOutMetaEq_trans hme3 hme2
            have hreg3 : out3.partial_reg_hi = out0.partial_reg_hi := hreg3'.trans hreg2
            let ab3 : DsAuxBufs := { abD with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
            have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
                DsAuxMem out0 ab3 ⋆ R) m3 := by
              unfold DsAuxMem; dsimp only [ab3]
              rw [hme2.2.2.2.2.2.1, hme2.2.2.2.2.2.2.1, hme2.2.2.2.2.2.2.2.1] at hm3
              exact sep_cast hm3 (by ac_rfl)
            clear hm3
            cases okE
            · sym => fsteps_nogrp; tactic =>
                exact hFail out3 ab3 m3 hme30 hreg3 hs4' ha2' (hv1'.trans hv1L2)
                  (hv2'.trans hv2L2) (hcn'.trans hcnL2) hscrEq2
                  (by rw [dsAuxMem_eq_of_meta ab3 hme30]; exact hm3Full)
            obtain ⟨_, _, hEncBd⟩ := hokE rfl
            have hCtx2 : DualCtxSound ps.n.toNat thetaWs out2 := by
              have h := hCtx; unfold DualCtxSound at h ⊢
              rw [hme2.1, hme2.2.1, hme2.2.2.1]; exact h
            obtain ⟨errHi, cnHi, _, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩ :=
              hEncBd hCtx2.2.2.2.1 hCtx2.2.2.2.2.2.1
            have hEnc := ds_cs_dot_enclose hCtx2 hcnF hcnNN
              hdn.2.2.2.2.1 hdn.2.2.2.2.2 hcaSq herrLe hloLe hhiGe
            have hm3U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                  ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                  ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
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
            have hcm := (hColsM j2.toNat (by omega) (by omega)).1
            have hj21 := bv64_add1_toNat j2 (by omega)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [f64]) (fun _ m' => m' = m3)
                  (fun _ (smv, ()) m' hm' => by
                    subst m'
                    sym =>
                      fsteps_nogrp
                      fcall hMulHi; rename_i uj2 hUj2
                      fsteps_nogrp
                      fcall hAddHi; rename_i usqN hUsqN
                      fsteps_nogrp
                      fcall hSubLo; rename_i wLo hwLo
                      fsteps_nogrp
                      fcall hSubHi; rename_i wHi hwHi
                      fsteps_nogrp
                      ftactic =>
                        have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
                            DsAuxMem out0 ab3 ⋆ R) m3 := by
                          unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                            BwenDsOutStruct.toWords
                          simp only [hngNe, ↓reduceIte]; exact sep_cast hm3U (by ac_rfl)
                        refine head_wp_call (vs := (probPtr, j2, wLo, wHi, ())) rfl
                          (hCoordConj (probPtr, j2, wLo, wHi, ()) m3 _ X ⟨ps, pb,
                            array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                            BwenDsOutMem outPtr out3 ⋆ DsAuxMem out0 ab3 ⋆ R,
                            sep_cast hm3Full (by ac_rfl),
                            hMeta, by omega, hcm, fun cj hcj => ?_⟩)
                        clear hm3Full
                        sym =>
                          fsteps_nogrp
                          fcall hAddHi; rename_i h2N hH2N
                          fsteps_nogrp
                          · tactic => rw [hj21]; omega
                          · tactic =>
                              have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                  array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
                                  DsAuxMem out0 ab3 ⋆ R) m3 := by
                                unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                                  BwenDsOutStruct.toWords
                                simp only [hngNe, ↓reduceIte]; exact sep_cast hm3U (by ac_rfl)
                              refine
                                ⟨by rw [hj21]; omega, by rw [hj21]; omega, fun c hc1 hc2 => ?_,
                                 fun hUNF h2NF P hVal => ?_,
                                 out3, ab3, hme30, hreg3, hs4', ha2',
                                 hv1'.trans hv1L2, hv2'.trans hv2L2, hcn'.trans hcnL2,
                                 hscrEq2, hm3Full⟩
                              · rw [hj21] at hc2
                                by_cases hlt : c < j2.toNat
                                · exact hXdone2 c hc1 hlt
                                · obtain rfl : c = j2.toNat := by omega
                                  exact hdn.1
                              · obtain ⟨husqF, huj2F, haddU⟩ := hUsqN hUNF
                                obtain ⟨hujF, _, hmulU⟩ := hUj2 huj2F
                                obtain ⟨hh2F, hcjF, haddC⟩ := hH2N h2NF
                                obtain ⟨uPrev, cPrev, hsumU, hsumC, hbdP⟩ :=
                                  hTryInv husqF hh2F P hVal
                                obtain ⟨hwLoF, hwHiF, hcc⟩ := hcj hcjF
                                have hloB := (hwLo hwLoF).2.2
                                have hhiB := (hwHi hwHiF).2.2
                                have hPn := hVal.1; have hPp := hVal.2.1
                                have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                let uNext : RVec P.p := fun c =>
                                  if c.val = j2.toNat then f64ValRat r else uPrev c
                                let cNext : RVec P.p := fun c =>
                                  if c.val = j2.toNat then f64ValRat cj else cPrev c
                                refine ⟨uNext, cNext, ?_, ?_, fun c hc1 hc2 z hloS hhiS => ?_⟩
                                · rw [hj21]
                                  have hst := rangeSum_update (p := P.p) (g0 := g0Bv.toNat)
                                    (j := j2.toNat) (by omega) (by omega)
                                    (fun c => ratSq (uPrev c)) (ratSq (f64ValRat r))
                                  have hcongr : rangeSum g0Bv.toNat (j2.toNat + 1) (fun c =>
                                    ratSq (uNext c)) =
                                      rangeSum g0Bv.toNat (j2.toNat + 1)
                                        (fun c =>
                                          if c.val =
                                            j2.toNat then ratSq (f64ValRat r) else ratSq
                                              (uPrev c)) :=
                                    rangeSum_congr fun c _ _ => by dsimp only [uNext]; split <;> rfl
                                  have hsqLe : ratSq (f64ValRat r) ≤ f64ValRat uj2 := by
                                    unfold ratSq; exact hmulU
                                  rw [hcongr, hst]; grind
                                · rw [hj21]
                                  have hst := rangeSum_update (p := P.p) (g0 := g0Bv.toNat)
                                    (j := j2.toNat) (by omega) (by omega) cPrev (f64ValRat cj)
                                  dsimp only [cNext]; rw [hst]; grind
                                · rw [hj21] at hc2; dsimp only [uNext, cNext]
                                  by_cases heq : c.val = j2.toNat
                                  · simp only [heq, ↓reduceIte]
                                    have hdotEq : dot (fun i : Fin ps.n.toNat =>
                                        f64ValRat (pb.xWs.getD (j2.toNat * ps.n.toNat +
                                          i.val) 0#64))
                                        (fun i : Fin ps.n.toNat =>
                                          f64ValRat (thetaWs.getD i.val 0#64)) =
                                        P.xtVec (fun i =>
                                          f64ValRat (thetaWs.getD i.val 0#64)) c := by
                                      unfold dot UnifiedProb.xtVec UnifiedProb.col
                                      refine finSum_eq_of_dim hPn _ _ fun i hi1 hi2 => ?_
                                      dsimp only; rw [hPn, ← heq, (hX ⟨i, hi2⟩ c).2]
                                    dsimp only at hEnc; rw [hdotEq] at hEnc
                                    have h1 := hcc P hVal (by omega)
                                      (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c -
                                        f64ValRat r) z
                                      (by grind) (by grind)
                                    have hfin : (⟨j2.toNat, by omega⟩ : Fin P.p) = c :=
                                      Fin.ext heq.symm
                                    rw [hfin] at h1; exact h1 hloS hhiS
                                  · simp only [heq, ↓reduceIte]
                                    exact hbdP c hc1 (by omega) z hloS hhiS)
                  (fun _ _ => by
                    clear hTryInv hEnc hdn hQ hJif hFail
                    sym => fsteps; all_goals tactic => exact rfl)
    · -- Exit Loop B: check `unorm_chk <= gw` -> return `h2_try`, else `scale = 0`
      fcall hSqrtHi; rename_i unormChk hUnormChk
      fsteps_nogrp
      · ftactic =>
          clear hm2P RprobB
          have hm2U : (array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi,
              out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi, out2.ct_hi, out2.eta_n,
              out2.partial_conj_hi, out2.partial_reg_hi, out2.pS4, out2.pA2_4,
              out2.pCacheVlo, out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut,
              out2.screenBase, out2.certified, out2.screenedCount, out2.errCode] ⋆
              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
               DsAuxMem out0 ab2 ⋆ R)) m2 := by
            unfold BwenDsOutMem BwenDsOutStruct.toWords at hm2; exact sep_cast hm2 (by ac_rfl)
          clear hm2
          sym =>
            fsteps_nogrp
            tactic =>
              have hj2Eq : j2.toNat = g1Bv.toNat := by omega
              have hunF : f64IsFinite unormChk = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hunLe : f64ValRat unormChk ≤ f64ValRat gwW :=
                (fcmpLeaf_eq_rat_le hunF (hgwEq ▸ hgwF)).mp (by assumption)
              have hh2F : f64IsFinite h2T = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
              obtain ⟨husqF, _, hunNN, hunSq⟩ := hUnormChk hunF
              let outF : BwenDsOutStruct := { out2 with partial_conj_hi := h2T }
              refine hQ true outF ab2 _ hme2 hreg2 hs4L2 ha2L2 hv1L2 hv2L2 hcnL2 hscrEq2 ?_
                fun _ =>
                  ⟨hh2F, fun c hc1 hc2 => hXdone2 c (by omega) (by omega), fun P hVal hg => ?_⟩
              · rw [dsAuxMem_eq_of_meta (out1 := outF) ab2 hme2]
                dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outF]; framecalc
              · obtain ⟨uVec, cVec, hsumU, hsumC, hbdC⟩ := hTryInv husqF hh2F P hVal
                have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                have hngPos : ps.nGroups.toNat > 0 := by
                  have : ps.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h); omega
                have hG2 :=
                  hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by have := hVal.2.2.1; omega)
                have hkdEq : P.gKind ⟨g.toNat, hg⟩ = .groupSgl := by
                  have h := (hG2.2 ⟨g.toNat, hg⟩).1
                  rw [hKindSgl] at h; unfold bwenKindGroupSgl at h
                  rcases bwen_gkind_decode_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                  · omega
                  · omega
                  · exact h2
                have hgwP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
                  rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2
                rw [hj2Eq, hg0N, hg1N, hg0Eq, hg1Eq] at hsumU hsumC hbdC
                exact groupSgl_infconv_blockConj P ⟨g.toNat, hg⟩ _ uVec cVec hkdEq
                  (Rat.le_trans hsumU
                    (Rat.le_trans hunSq (ratSq_le_of_le_nonneg hunNN (hgwP ▸ hunLe))))
                  hbdC hsumC
      · ftactic =>
          clear hm2P RprobB
          have hm2U : (array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi,
              out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi, out2.ct_hi, out2.eta_n,
              out2.partial_conj_hi, out2.partial_reg_hi, out2.pS4, out2.pA2_4,
              out2.pCacheVlo, out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut,
              out2.screenBase, out2.certified, out2.screenedCount, out2.errCode] ⋆
              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
               DsAuxMem out0 ab2 ⋆ R)) m2 := by
            unfold BwenDsOutMem BwenDsOutStruct.toWords at hm2; exact sep_cast hm2 (by ac_rfl)
          clear hm2
          sym =>
            fsteps_nogrp
            tactic =>
              let outE : BwenDsOutStruct := { out2 with errCode := bwenErrDualInfeas }
              refine hFail outE ab2 _ hme2 hreg2 hs4L2 ha2L2 hv1L2 hv2L2 hcnL2 hscrEq2 ?_
              rw [dsAuxMem_eq_of_meta (out1 := outE) ab2 hme2]
              dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE, bwenErrDualInfeas]
              framecalc
      all_goals tactic =>
        exact hJif out2 ab2 j2 m2 hme2 hreg2 hs4L2 ha2L2 hv1L2 hv2L2 hcnL2 hscrEq2 hm2

public theorem ds_sgl_gen_br2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jscale : Cont [f64]}
    {probPtr g betaPtr thetaPtr outPtr bnorm2 g0Bv g1Bv gwW : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hNextDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hngNe : ps.nGroups ≠ 0#64)
    (hKindSgl : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl)
    (hColsM : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true) (hgwEq : gwW =
      pb.gWws.getD g.toNat 0#64)
    (hBnormF : fcmpLeaf .gt .d bnorm2 0#64 = false)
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
    (hJfinal : ∀ (scale : BitVec 64) (outS : BwenDsOutStruct) (abS : DsAuxBufs) (mS : Mem 64),
      DsOutMetaEq outS out0 → outS.partial_reg_hi = out0.partial_reg_hi →
      abS.s4Ws.length = 4 → abS.a2Ws.length = 4 →
      abS.vloWs.length = ab0.vloWs.length → abS.vhiWs.length = ab0.vhiWs.length →
      abS.cnWs.length = ab0.cnWs.length → abS.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr outS ⋆ DsAuxMem out0 abS ⋆ R) mS →
      (fcmpLeaf .gt .d bnorm2 0#64 = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          ∃ uVec : RVec P.p,
            rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (uVec c)) ≤
              ratSq (P.gWeight ⟨g.toNat, hg⟩) ∧
            ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
              ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
                f64IsFinite uj = true ∧ f64ValRat uj = uVec c) →
      Jscale (scale, ()) mS)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      (ok = true →
        f64IsFinite out'.partial_conj_hi = true ∧
        (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
          ValidatedColX pb ps.n.toNat c) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          P.BlockConjBound ⟨g.toNat, hg⟩
            (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
            (f64ValRat out'.partial_conj_hi)) →
      Q (ok, ()) m') :
    wp Γ Q X (dsSglGenBr2Sub probPtr thetaPtr outPtr ps.n g0Bv g1Bv gwW
      out0.pS4 out0.pA2_4 (Jscale, ())) mem := by
  unfold dsSglGenBr2Sub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  have hmPack0 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
    simp only [hngNe, ↓reduceIte]; exact sep_cast hmU0 (by ac_rfl)
  clear hmU0
  have hZeroScale : ∀ (outZ : BwenDsOutStruct) (abZ : DsAuxBufs) (mZ : Mem 64),
      DsOutMetaEq outZ out0 → outZ.partial_reg_hi = out0.partial_reg_hi →
      abZ.s4Ws.length = 4 → abZ.a2Ws.length = 4 →
      abZ.vloWs.length = ab0.vloWs.length → abZ.vhiWs.length = ab0.vhiWs.length →
      abZ.cnWs.length = ab0.cnWs.length → abZ.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr outZ ⋆ DsAuxMem out0 abZ ⋆ R) mZ →
      Jscale (0#64, ()) mZ := fun outZ abZ mZ hmeZ hregZ hs4Z ha2Z hv1Z hv2Z hcnZ hscrZ hmZ =>
    hJfinal 0#64 outZ abZ mZ hmeZ hregZ hs4Z ha2Z hv1Z hv2Z hcnZ hscrZ hmZ
      fun hb => by
        have hF : fcmpLeaf .gt .d bnorm2 0#64 = false := hBnormF
        rw [hF] at hb; cases hb
  -- Loop A: compute heuristic `sm_sq` (`j ∈ [g0, g1)`) — only needs memory preservation!
  refine wp_loop_inv (ts := [f64, i64])
    (fun (_smSq, j, ()) mL =>
      g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat ∧
      ∃ (outL : BwenDsOutStruct) (abL : DsAuxBufs),
        DsOutMetaEq outL out0 ∧ outL.partial_reg_hi = out0.partial_reg_hi ∧
        abL.s4Ws.length = 4 ∧ abL.a2Ws.length = 4 ∧
        abL.vloWs.length = ab0.vloWs.length ∧ abL.vhiWs.length = ab0.vhiWs.length ∧
        abL.cnWs.length = ab0.cnWs.length ∧ abL.scrBs = ab0.scrBs ∧
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL)
    (fun (_, j, ()) _ => g1Bv.toNat - j.toNat)
    (fun Ja hJa => by
      sym => fsteps_nogrp; tactic =>
        exact ⟨Nat.le_refl _, by omega, out0, ab0, dsOutMetaEq_refl out0, rfl,
          hs4L0, ha2L0, rfl, rfl, rfl, rfl, hmPack0⟩)
    (fun Ja (smSq, j, ()) mL hinvA ihA => ?_)
  clear hmPack0
  rcases hinvA with ⟨hjLo, hjHi, outL, abL, hmeL, hregL,
    hs4L, ha2L, hv1L, hv2L, hcnL, hscrEq, hmL⟩
  have hmLP : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
        ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
       (if ps.nGroups = 0#64 then emp
        else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
             array (t := i32) ps.pGroupKind pb.gKindWs ⋆
             array64 ps.pGroupW pb.gWws) ⋆
       array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
       BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R)) mL := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords at hmL; exact sep_cast hmL (by ac_rfl)
  generalize (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
    BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) = RprobA at hmLP
  sym =>
    fsteps_nogrp
    · -- Body Loop A: `iv_dot_and_norm_f64` + `bwen_ds_enclose_cache` + `sm_sq`
      ftactic =>
        have hjLt : j.toNat < g1Bv.toNat := by assumption
        have hmD1 : (cell64 out0.pS4 (abL.s4Ws.getD 0 0#64) ⋆
            cell64 out0.pA2_4 (abL.a2Ws.getD 0 0#64) ⋆
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
             BwenDsOutMem outPtr outL ⋆
             array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
             array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
             (if out0.pCacheVlo = 0#64 then emp
              else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                   array64 out0.pCacheCn abL.cnWs) ⋆
             (if out0.pScreenOut = 0#64 then emp
              else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)) mL := by
          unfold DsAuxMem at hmL
          rw [array64_split_head (by omega : 1 ≤ abL.s4Ws.length),
              array64_split_head (by omega : 1 ≤ abL.a2Ws.length)] at hmL
          exact sep_cast hmL (by ac_rfl)
        clear hmL
        refine head_wp_call
          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())) rfl
          (hDotNorm (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ()) mL _ X
            ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat,
             thetaWs, abL.s4Ws.getD 0 0#64, abL.a2Ws.getD 0 0#64, _, hmD1,
             fun mR hmR =>
               ⟨probMem_col1_slice_meta (R := array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                  BwenDsOutMem outPtr outL ⋆ array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                  array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
                  (if out0.pCacheVlo = 0#64 then emp
                   else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                        array64 out0.pCacheCn abL.cnWs) ⋆
                  (if out0.pScreenOut = 0#64 then emp
                   else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)
                  (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenDsOutMem outPtr outL ⋆
                  array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                  array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
                  (if out0.pCacheVlo = 0#64 then emp
                   else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                        array64 out0.pCacheCn abL.cnWs) ⋆
                  (if out0.pScreenOut = 0#64 then emp
                   else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R,
                 sep_cast hmR (by ac_rfl)⟩⟩,
             by have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                have h1 : (j.toNat + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                  Nat.mul_le_mul_right ps.n.toNat (by omega)
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1
                simp [List.length_take, List.length_drop]; omega,
             hthL, hn58, fun ok1 s0 a2_0 mD hmD' hok1 => ?_⟩)
        clear hmD1
        let s4' := abL.s4Ws.set 0 s0
        let a2' := abL.a2Ws.set 0 a2_0
        have hs4' : s4'.length = 4 := by simp [s4', hs4L]
        have ha2' : a2'.length = 4 := by simp [a2', ha2L]
        let abD : DsAuxBufs := { abL with s4Ws := s4', a2Ws := a2' }
        have hmDFull : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
            DsAuxMem out0 abD ⋆ R) mD := by
          unfold DsAuxMem; dsimp only [abD, s4', a2']
          rw [← array64_join_head (by omega : 1 ≤ abL.s4Ws.length),
              ← array64_join_head (by omega : 1 ≤ abL.a2Ws.length)]
          exact sep_cast hmD' (by ac_rfl)
        clear hmD'
        cases ok1
        · have hmDU : (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
              outL.tmp_lo, outL.tmp_hi, outL.inv_1mc_hi, outL.ct_hi, outL.eta_n,
              outL.partial_conj_hi, outL.partial_reg_hi, outL.pS4, outL.pA2_4,
              outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
              outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
               DsAuxMem out0 abD ⋆ R)) mD := by
            unfold BwenDsOutMem BwenDsOutStruct.toWords at hmDFull
            exact sep_cast hmDFull (by ac_rfl)
          clear hmDFull
          sym => fsteps_nogrp; tactic =>
            let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
            refine hFail outE abD _ hmeL hregL hs4' ha2' hv1L hv2L hcnL hscrEq ?_
            rw [dsAuxMem_eq_of_meta (out1 := outE) abD hmeL]
            dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE, bwenErrDualNonfin]
            framecalc
        have hmEnc : (BwenDsOutMem outPtr outL ⋆
            (if outL.pCacheVlo = 0#64 then emp
             else array64 outL.pCacheVlo abD.vloWs ⋆ array64 outL.pCacheVhi abD.vhiWs ⋆
                  array64 outL.pCacheCn abD.cnWs) ⋆
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
             array64 out0.pS4 abD.s4Ws ⋆ array64 out0.pA2_4 abD.a2Ws ⋆
             (if out0.pScreenOut = 0#64 then emp
              else array (t := i8) out0.pScreenOut abD.scrBs) ⋆ R)) mD := by
          unfold DsAuxMem at hmDFull
          rw [← hmeL.2.2.2.2.2.1, ← hmeL.2.2.2.2.2.2.1, ← hmeL.2.2.2.2.2.2.2.1] at hmDFull
          exact sep_cast hmDFull (by ac_rfl)
        clear hmDFull
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call
              (vs := (abD.s4Ws[0]'(by dsimp only [abD]; omega),
                abD.a2Ws[0]'(by dsimp only [abD]; omega), j, outPtr, ())) rfl
              (hEncCache (abD.s4Ws[0]'(by dsimp only [abD]; omega),
                abD.a2Ws[0]'(by dsimp only [abD]; omega), j, outPtr, ()) mD _ X
                ⟨outL, abD.vloWs, abD.vhiWs, abD.cnWs, _, hmEnc,
                 fun hne => by
                   have h := hCacheL (fun h0 => hne (hmeL.2.2.2.2.2.1.trans h0))
                   dsimp only [abD]; omega,
                 fun okE out3 vlo' vhi' cn' m3 hme3 hreg3' hv1' hv2' hcn' hm3 _ => ?_⟩)
            clear hmEnc
            have hme30 : DsOutMetaEq out3 out0 := dsOutMetaEq_trans hme3 hmeL
            have hreg3 : out3.partial_reg_hi = out0.partial_reg_hi := hreg3'.trans hregL
            let ab3 : DsAuxBufs := { abD with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
            have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
                DsAuxMem out0 ab3 ⋆ R) m3 := by
              unfold DsAuxMem; dsimp only [ab3]
              rw [hmeL.2.2.2.2.2.1, hmeL.2.2.2.2.2.2.1, hmeL.2.2.2.2.2.2.2.1] at hm3
              exact sep_cast hm3 (by ac_rfl)
            clear hm3
            cases okE
            · sym => fsteps_nogrp; tactic =>
                exact hFail out3 ab3 m3 hme30 hreg3 hs4' ha2' (hv1'.trans hv1L)
                  (hv2'.trans hv2L) (hcn'.trans hcnL) hscrEq
                  (by rw [dsAuxMem_eq_of_meta ab3 hme30]; exact hm3Full)
            have hm3U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                  array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                array64 outPtr [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi, out3.tmp_lo,
                  out3.tmp_hi,
                  out3.inv_1mc_hi, out3.ct_hi, out3.eta_n, out3.partial_conj_hi,
                    out3.partial_reg_hi,
                  out3.pS4, out3.pA2_4, out3.pCacheVlo, out3.pCacheVhi, out3.pCacheCn,
                    out3.pScreenOut,
                  out3.screenBase, out3.certified, out3.screenedCount, out3.errCode] ⋆
                DsAuxMem out0 ab3 ⋆ R) m3 := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                BwenDsOutStruct.toWords at hm3Full
              simp only [hngNe, ↓reduceIte] at hm3Full; exact sep_cast hm3Full (by ac_rfl)
            clear hm3Full
            have hj1 := bv64_add1_toNat j (by omega)
            sym =>
              fsteps
              all_goals ftactic =>
                sym =>
                  fcall hMulHi; rename_i _ _
                  fsteps
                  fcall hAddHi; rename_i _ _
                  fsteps
                  · tactic => rw [hj1]; omega
                  · tactic =>
                      have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                          array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
                          DsAuxMem out0 ab3 ⋆ R) m3 := by
                        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                          BwenDsOutStruct.toWords
                        simp only [hngNe, ↓reduceIte]; exact sep_cast hm3U (by ac_rfl)
                      exact ⟨by rw [hj1]; omega, by rw [hj1]; omega, out3, ab3, hme30, hreg3,
                        hs4', ha2', hv1'.trans hv1L, hv2'.trans hv2L, hcn'.trans hcnL,
                        hscrEq, hm3Full⟩
    · -- Exit Loop A: `sm_norm = f64_sqrt_hi(sm_sq)` -> optional trial Loop B
      fcall hSqrtHi; rename_i smNorm _
      ftactic =>
        clear hmLP RprobA
        refine wp_join_group (ts := [f64, i64])
          (fun (scZ, _, ()) mZ => scZ = 0#64 ∧ ∃ (outZ : BwenDsOutStruct) (abZ : DsAuxBufs),
            DsOutMetaEq outZ out0 ∧ outZ.partial_reg_hi = out0.partial_reg_hi ∧
            abZ.s4Ws.length = 4 ∧ abZ.a2Ws.length = 4 ∧
            abZ.vloWs.length = ab0.vloWs.length ∧ abZ.vhiWs.length = ab0.vhiWs.length ∧
            abZ.cnWs.length = ab0.cnWs.length ∧ abZ.scrBs = ab0.scrBs ∧
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
              BwenDsOutMem outPtr outZ ⋆ DsAuxMem out0 abZ ⋆ R) mZ)
          (fun _ (scZ, _, ()) mZ ⟨hZ0, outZ, abZ, hmeZ, hregZ, hs4Z, ha2Z, hv1Z, hv2Z, hcnZ, hscrZ,
            hmZ⟩ => by
            subst hZ0
            exact hZeroScale outZ abZ mZ hmeZ hregZ hs4Z ha2Z hv1Z hv2Z hcnZ hscrZ hmZ)
          (fun Jif hJif => by
            sym =>
              fsteps_nogrp
              all_goals ftactic =>
                first
                | exact ⟨rfl, outL, abL, hmeL, hregL, hs4L, ha2L, hv1L, hv2L, hcnL, hscrEq, hmL⟩
                | refine wp_join_group (ts := [f64]) (fun _ m' => m' = mL)
                    (fun _ (scTry, ()) m' hm' => by
                      subst m'
                      fsplit_wp (ds_sgl_gen_br2_loopb_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi
                        hDotNorm hEncCache hCoordConj hMeta hCtx hngNe hKindSgl hColsM hCacheL
                        hg0N hg1N hg0Lt1' hg1LeP' hgwF hgwEq hmeL hregL hs4L ha2L hv1L hv2L hcnL
                          hscrEq hmL
                        (fun outZ abZ jZ mZ hmeZ hregZ hs4Z ha2Z hv1Z hv2Z hcnZ hscrZ hmZ =>
                          hJif (0#64, jZ, ()) mZ ⟨rfl, outZ, abZ, hmeZ, hregZ, hs4Z, ha2Z, hv1Z,
                            hv2Z, hcnZ, hscrZ, hmZ⟩)
                        hQ))
                    (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        · tactic => exact rfl
                        · fcall hDivLo; rename_i _ _
                          fsteps_nogrp
                          fcall hNextDn; rename_i _ _
                          fsteps_nogrp
                          tactic => exact rfl))

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGenBr2
