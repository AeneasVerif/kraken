/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SglGenBr2
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge3
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.SglGen`: General Group-SGL Evaluator WP Proof

Verifies `bwen_ds_sgl_gen_eval` and `bwen_ds_group_eval` (`bwen_dual_shard.h`) with `0` `sorry`
and `0` `maxHeartbeats` overrides (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGen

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

/-! ## 1. Pure Helpers -/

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

private theorem floatResultRel_unique_of_finite {res : UnpackedFloat}
    {a b : BitVec 64} (ha : floatResultRel .d res a) (hb : floatResultRel .d res b)
    (hbF : f64IsFinite b = true) : a = b := by
  obtain ⟨hnotNan, hbEq⟩ := floatResultRel_eq_pack_of_finite hb hbF
  exact (floatResultRel_eq_pack_of_res_not_nan ha hnotNan).trans hbEq.symm

private theorem floatResultRel_mul_zero_left {b r : BitVec 64}
    (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0#64) (unpackFloat .d b)) r) :
    f64IsFinite r = true ∧ f64ValRat r = 0 := by
  have hbf : (unpackFloat .d b).isFinite = true := (f64IsFinite_iff_isFinite b).symm.trans hb
  have hz : unpackFloat .d 0#64 = .zero .positive := rfl
  rw [hz] at hrel
  cases hu : unpackFloat .d b with
  | notANumber => rw [hu] at hbf; cases hbf
  | infinity s => rw [hu] at hbf; cases hbf
  | zero s =>
    rw [hu,
      show UnpackedFloat.mul .binary64 (.zero .positive) (.zero s) =
        .zero (.positive * s) from rfl] at hrel
    have hr := floatResultRel_eq_pack_of_res_not_nan hrel (by cases s <;> decide)
    rw [hr]; exact ⟨(pack_zero_props _).1, (pack_zero_props _).2.1⟩
  | finite s m e hm =>
    rw [hu,
      show UnpackedFloat.mul .binary64 (.zero .positive) (.finite s m e hm) =
        .zero (.positive * s) from rfl] at hrel
    have hr := floatResultRel_eq_pack_of_res_not_nan hrel (by cases s <;> decide)
    rw [hr]; exact ⟨(pack_zero_props _).1, (pack_zero_props _).2.1⟩

private c0_subexpr! dsSglGenMainSub from bwen_ds_sgl_gen_eval_body at
  [to_group, body 0, to_group, body 0, to_group, body 0]

private theorem le_two_of_decodeBlockKind_isSome {k : Nat}
    (h : (decodeBlockKind k).isSome = true) : k ≤ 2 := by
  unfold decodeBlockKind at h
  match k with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | n + 3 => simp at h

/-! ## 2. `bwen_ds_sgl_gen_eval_wp` -/


private c0_subexpr! dsSglGenFinalSub from dsSglGenMainSub at
  [to_group, body 0]

private c0_subexpr! dsSglGenFinalKLoopSub from dsSglGenFinalSub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, body 0]

private c0_subexpr! dsSglGenBr1Sub from dsSglGenMainSub at
  [to_group, entry, to_jnz, jnzT, to_group]


private theorem ds_sgl_gen_final_kloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jl : Cont [f64, i64]}
    {probPtr g betaPtr thetaPtr outPtr bnorm2 g0Bv g1Bv scale h2Hi j cnt : BitVec 64}
    {useBetaDir : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs s4N a2N : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mD : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hngNe : ps.nGroups ≠ 0#64)
    (hColsM : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hUseB : useBetaDir = fcmpLeaf .gt .d bnorm2 0#64)
    (hjLo : g0Bv.toNat ≤ j.toNat) (hcntCases : cnt = 4#64 ∨ cnt = 1#64)
    (hcntBound : j.toNat + cnt.toNat ≤ g1Bv.toNat)
    (hs4NL : s4N.length = 4) (ha2NL : a2N.length = 4)
    (hDotOk : ∀ t : Nat, t < cnt.toNat →
      DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t) (s4N.getD t 0#64) (a2N.getD t 0#64))
    (hH2Inv : f64IsFinite h2Hi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
        ∀ uVec : RVec P.p,
          (fcmpLeaf .gt .d bnorm2 0#64 = true →
            ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
              ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
                f64IsFinite uj = true ∧ f64ValRat uj = uVec c) →
          (fcmpLeaf .gt .d bnorm2 0#64 ≠ true → ∀ c : Fin P.p, uVec c = 0) →
          ∃ cVec : RVec P.p,
            rangeSum g0Bv.toNat j.toNat cVec ≤ f64ValRat h2Hi ∧
            ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j.toNat →
              ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
                  P.penCoord c z + cVec c)
    (hmeL : DsOutMetaEq outL out0) (hregL : outL.partial_reg_hi = out0.partial_reg_hi)
    (hv1L : abL.vloWs.length = ab0.vloWs.length) (hv2L : abL.vhiWs.length = ab0.vhiWs.length)
    (hcnL : abL.cnWs.length = ab0.cnWs.length) (hscrEq : abL.scrBs = ab0.scrBs)
    (hmD : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 { abL with s4Ws := s4N, a2Ws := a2N } ⋆ R) mD)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' → Q (false, ()) m')
    (hDone : ∀ (h2K : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs) (m2 : Mem 64),
      DsOutMetaEq out2 out0 → out2.partial_reg_hi = out0.partial_reg_hi →
      ab2.s4Ws.length = 4 → ab2.a2Ws.length = 4 →
      ab2.vloWs.length = ab0.vloWs.length → ab2.vhiWs.length = ab0.vhiWs.length →
      ab2.cnWs.length = ab0.cnWs.length → ab2.scrBs = ab0.scrBs →
      (f64IsFinite h2K = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          ∀ uVec : RVec P.p,
            (fcmpLeaf .gt .d bnorm2 0#64 = true →
              ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
                ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                  (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
                  f64IsFinite uj = true ∧ f64ValRat uj = uVec c) →
            (fcmpLeaf .gt .d bnorm2 0#64 ≠ true → ∀ c : Fin P.p, uVec c = 0) →
            ∃ cVec : RVec P.p,
              rangeSum g0Bv.toNat (j.toNat + cnt.toNat) cVec ≤ f64ValRat h2K ∧
              ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j.toNat + cnt.toNat →
                ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                  (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
                    P.penCoord c z + cVec c) →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 →
      Jl (h2K, j + cnt, ()) m2) :
    wp Γ Q X (dsSglGenFinalKLoopSub probPtr betaPtr outPtr out0.pS4 out0.pA2_4
      useBetaDir scale (Jl, ()) h2Hi j cnt) mD := by
  unfold dsSglGenFinalKLoopSub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
  let abD : DsAuxBufs := { abL with s4Ws := s4N, a2Ws := a2N }
  refine wp_loop_inv (ts := [f64, i64])
    (fun (h2K, k, ()) m2 =>
      k.toNat ≤ cnt.toNat ∧
      (f64IsFinite h2K = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          ∀ uVec : RVec P.p,
            (fcmpLeaf .gt .d bnorm2 0#64 = true →
              ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
                ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                  (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
                  f64IsFinite uj = true ∧ f64ValRat uj = uVec c) →
            (fcmpLeaf .gt .d bnorm2 0#64 ≠ true → ∀ c : Fin P.p, uVec c = 0) →
            ∃ cVec : RVec P.p,
              rangeSum g0Bv.toNat (j.toNat + k.toNat) cVec ≤ f64ValRat h2K ∧
              ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j.toNat + k.toNat →
                ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                  (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
                    P.penCoord c z + cVec c) ∧
      ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
        DsOutMetaEq out2 out0 ∧ out2.partial_reg_hi = out0.partial_reg_hi ∧
        ab2.s4Ws = s4N ∧ ab2.a2Ws = a2N ∧
        ab2.vloWs.length = ab0.vloWs.length ∧ ab2.vhiWs.length = ab0.vhiWs.length ∧
        ab2.cnWs.length = ab0.cnWs.length ∧ ab2.scrBs = ab0.scrBs ∧
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2)
    (fun (_, k, ()) _ => cnt.toNat - k.toNat)
    (fun Jk hJk => by
      sym => fsteps_nogrp; tactic =>
        have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
        exact ⟨by rw [h0]; exact Nat.zero_le _,
          fun h => by rw [h0, Nat.add_zero]; exact hH2Inv h,
          outL, abD, hmeL, hregL, rfl, rfl, hv1L, hv2L, hcnL, hscrEq, hmD⟩)
    (fun Jk (h2K, k, ()) m2 hinvK ihK => ?_)
  rcases hinvK with ⟨hkLe, hH2K, out2, ab2, hme2, hreg2,
    hs4Eq, ha2Eq, hv1L2, hv2L2, hcnL2, hscrEq2, hm2⟩
  have hm2S : (array64 out0.pS4 s4N ⋆ array64 out0.pA2_4 a2N ⋆
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
       BwenDsOutMem outPtr out2 ⋆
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
    · ftactic =>
        have hm2 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
            DsAuxMem out0 ab2 ⋆ R) m2 := by
          unfold DsAuxMem; rw [hs4Eq, ha2Eq]; exact sep_cast hm2S (by ac_rfl)
        clear hm2S
        have hkLt : k.toNat < cnt.toNat := by assumption
        have hjk : (j + k).toNat = j.toNat + k.toNat := bv64_add_toNat j k (by omega)
        have hdn := hDotOk k.toNat hkLt
        have hcm := (hColsM (j.toNat + k.toNat) (by omega) (by omega)).1
        have hgs4 : s4N[k.toNat]'(by omega) = s4N.getD k.toNat 0#64 :=
          getElem_eq_getD _ 0#64 (by omega) rfl
        have hga2 : a2N[k.toNat]'(by omega) = a2N.getD k.toNat 0#64 :=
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
          rw [← hme2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.2.1] at hm2
          exact sep_cast hm2 (by ac_rfl)
        clear hm2
        refine head_wp_call
          (vs := (s4N[k.toNat]'(by omega), a2N[k.toNat]'(by omega), j + k, outPtr, ())) rfl
          (hEncCache (s4N[k.toNat]'(by omega), a2N[k.toNat]'(by omega), j + k, outPtr, ()) m2 _ X
            ⟨out2, ab2.vloWs, ab2.vhiWs, ab2.cnWs, _, hmEnc,
             fun hne => by have h := hCacheL (fun h0 => hne (hme2.2.2.2.2.2.1.trans h0)); omega,
             fun okE out3 vlo' vhi' cn' m3 hme3 hreg3' hv1' hv2' hcn' hm3 hokE => ?_⟩)
        clear hmEnc
        have hme30 : DsOutMetaEq out3 out0 := dsOutMetaEq_trans hme3 hme2
        have hreg3 : out3.partial_reg_hi = out0.partial_reg_hi := hreg3'.trans hreg2
        let ab3 : DsAuxBufs := { ab2 with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
        have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
            DsAuxMem out0 ab3 ⋆ R) m3 := by
          unfold DsAuxMem; dsimp only [ab3]
          rw [hme2.2.2.2.2.2.1, hme2.2.2.2.2.2.2.1, hme2.2.2.2.2.2.2.2.1] at hm3
          exact sep_cast hm3 (by ac_rfl)
        clear hm3
        cases okE
        · sym => fsteps_nogrp; tactic =>
            exact hFail out3 ab3 m3 hme30 hreg3 (by rw [hs4Eq, hs4NL])
              (by rw [ha2Eq, ha2NL]) (hv1'.trans hv1L2) (hv2'.trans hv2L2)
              (hcn'.trans hcnL2) hscrEq2
              (by rw [dsAuxMem_eq_of_meta ab3 hme30]; exact hm3Full)
        obtain ⟨_, _, hEncBd⟩ := hokE rfl
        have hCtx2 : DualCtxSound ps.n.toNat thetaWs out2 := by
          have h := hCtx; unfold DualCtxSound at h ⊢
          rw [hme2.1, hme2.2.1, hme2.2.2.1]; exact h
        obtain ⟨errHi, cnHi, _, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩ :=
          hEncBd hCtx2.2.2.2.1 hCtx2.2.2.2.2.2.1
        rw [hgs4] at hloLe hhiGe
        rw [hga2] at hcaSq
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
        have hk1 := bv64_add1_toNat k (by omega)
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJuj : ∀ uj : BitVec 64,
                (∀ (P : UnifiedProb) (hVal : ValidatedProb ps pb P), ∀ hg : g.toNat < P.effNg,
                  ∀ uVec : RVec P.p,
                    (fcmpLeaf .gt .d bnorm2 0#64 = true →
                      ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
                        ∀ uj' : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                          (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj' →
                          f64IsFinite uj' = true ∧ f64ValRat uj' = uVec c) →
                    (fcmpLeaf .gt .d bnorm2 0#64 ≠ true → ∀ c : Fin P.p, uVec c = 0) →
                    f64ValRat uj = uVec ⟨j.toNat + k.toNat, by have := hVal.2.1; omega⟩) →
                J (uj, ()) m3 := by
              intro uj hujEq
              apply hJ (uj, ()) m3
              sym =>
                fsteps
                fcall hSubLo; rename_i wLo hwLo
                fsteps
                fcall hSubHi; rename_i wHi hwHi
                fsteps
                ftactic =>
                  have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                      array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
                      DsAuxMem out0 ab3 ⋆ R) m3 := by
                    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                      BwenDsOutStruct.toWords
                    simp only [hngNe, ↓reduceIte]; exact sep_cast hm3U (by ac_rfl)
                  refine head_wp_call (vs := (probPtr, j + k, wLo, wHi, ())) rfl
                    (hCoordConj (probPtr, j + k, wLo, wHi, ()) m3 _ X ⟨ps, pb,
                      array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                      BwenDsOutMem outPtr out3 ⋆ DsAuxMem out0 ab3 ⋆ R,
                      sep_cast hm3Full (by ac_rfl),
                      hMeta, by omega, hjk ▸ hcm, fun cj hcj => ?_⟩)
                  clear hm3Full
                  sym =>
                    fsteps_nogrp
                    · fcall hAddHi; rename_i h2Next hH2Next
                      fsteps_nogrp
                      · tactic => rw [hk1]; omega
                      · tactic =>
                          have hm3Full : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                              array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out3 ⋆
                              DsAuxMem out0 ab3 ⋆ R) m3 := by
                            unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                              BwenDsOutStruct.toWords
                            simp only [hngNe, ↓reduceIte]; exact sep_cast hm3U (by ac_rfl)
                          have hcjF : f64IsFinite cj = true :=
                            (f64IsFinite_iff_expMask cj).mpr (by assumption)
                          refine ⟨by rw [hk1]; omega, fun h2NF P hVal hg uVec huDet huZero => ?_,
                            out3, ab3, hme30, hreg3, hs4Eq, ha2Eq,
                            hv1'.trans hv1L2, hv2'.trans hv2L2,
                            hcn'.trans hcnL2, hscrEq2, hm3Full⟩
                          obtain ⟨hh2KF, _, haddLe⟩ := hH2Next h2NF
                          obtain ⟨cPrev, hsumP, hbdP⟩ := hH2K hh2KF P hVal hg uVec huDet huZero
                          have hPn := hVal.1; have hPp := hVal.2.1
                          have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          let cNext : RVec P.p := fun c =>
                            if c.val = j.toNat + k.toNat then f64ValRat cj else cPrev c
                          refine ⟨cNext, ?_, fun c hc1 hc2 z hloS hhiS => ?_⟩
                          · rw [hk1, ← Nat.add_assoc]
                            have hst := rangeSum_update (p := P.p) (g0 := g0Bv.toNat)
                              (j := j.toNat + k.toNat) (by omega) (by omega)
                              cPrev (f64ValRat cj)
                            dsimp only [cNext]; rw [hst]; grind
                          · rw [hk1, ← Nat.add_assoc] at hc2
                            dsimp only [cNext]
                            by_cases heq : c.val = j.toNat + k.toNat
                            · simp only [heq, ↓reduceIte]
                              obtain ⟨hwLoF, hwHiF, hcc⟩ := hcj hcjF
                              have hloB := (hwLo hwLoF).2.2
                              have hhiB := (hwHi hwHiF).2.2
                              have hdotEq : dot (fun i : Fin ps.n.toNat =>
                                  f64ValRat (pb.xWs.getD ((j.toNat + k.toNat) * ps.n.toNat +
                                    i.val) 0#64))
                                  (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
                                  P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c := by
                                unfold dot UnifiedProb.xtVec UnifiedProb.col
                                refine finSum_eq_of_dim hPn _ _ fun i hi1 hi2 => ?_
                                dsimp only; rw [hPn, ← heq, (hX ⟨i, hi2⟩ c).2]
                              dsimp only at hEnc; rw [hdotEq] at hEnc
                              have hujV := hujEq P hVal hg uVec huDet huZero
                              have hfinU : (⟨j.toNat + k.toNat, by omega⟩ : Fin P.p) = c :=
                                Fin.ext heq.symm
                              rw [hfinU] at hujV
                              have h1 := hcc P hVal (by omega)
                                (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c -
                                  uVec c) z
                                (by rw [← hujV]; grind) (by rw [← hujV]; grind)
                              have hfin : (⟨(j + k).toNat, by omega⟩ : Fin P.p) = c :=
                                Fin.ext (hjk.trans heq.symm)
                              rw [hfin] at h1; exact h1 hloS hhiS
                            · simp only [heq, ↓reduceIte]
                              exact hbdP c hc1 (by omega) z hloS hhiS
                    · tactic =>
                        let outE : BwenDsOutStruct := { out3 with errCode := bwenErrDualInfeas }
                        refine hFail outE ab3 _ hme30 hreg3 (by rw [hs4Eq, hs4NL])
                          (by rw [ha2Eq, ha2NL]) (hv1'.trans hv1L2) (hv2'.trans hv2L2)
                          (hcn'.trans hcnL2) hscrEq2 ?_
                        rw [dsAuxMem_eq_of_meta (out1 := outE) ab3 hme30]
                        dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                          BwenDsOutStruct.toWords, outE, bwenErrDualInfeas]
                        simp only [hngNe, ↓reduceIte]; framecalc
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic =>
                  intro P hVal hg uVec huDet _
                  have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                  have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                  have hPp := hVal.2.1
                  have hrel : floatResultRel .d (UnpackedFloat.mul .binary64
                      (unpackFloat .d scale) (unpackFloat .d (betaWs.getD (j.toNat +
                        k.toNat) 0#64))) r := by
                    rw [← getElem_eq_getD betaWs 0#64 (by omega) rfl]; assumption
                  exact (huDet (hUseB.symm.trans (by assumption)) ⟨j.toNat + k.toNat, by omega⟩
                    (by dsimp only; rw [← hg0Eq, ← hg0N]; omega)
                    (by dsimp only; rw [← hg1Eq, ← hg1N]; omega) r hrel).2
              · tactic =>
                  intro P hVal hg uVec _ huZero
                  have hne : fcmpLeaf .gt .d bnorm2 0#64 ≠ true := by
                    have hf : fcmpLeaf .gt .d bnorm2 0#64 = false :=
                      hUseB.symm.trans (by assumption)
                    rw [hf]; decide
                  change f64ValRat 0#64 = _
                  rw [f64ValRat_zero, huZero hne]
    · tactic =>
        have hm2 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
            DsAuxMem out0 ab2 ⋆ R) m2 := by
          unfold DsAuxMem; rw [hs4Eq, ha2Eq]; exact sep_cast hm2S (by ac_rfl)
        have hkEq : k.toNat = cnt.toNat := by omega
        exact hDone h2K out2 ab2 m2 hme2 hreg2 (by rw [hs4Eq, hs4NL])
          (by rw [ha2Eq, ha2NL]) hv1L2 hv2L2 hcnL2 hscrEq2 (hkEq ▸ hH2K) hm2

private theorem ds_sgl_gen_final_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr bnorm2 g0Bv g1Bv scale : BitVec 64}
    {useBetaDir : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outS : BwenDsOutStruct} {ab0 abS : DsAuxBufs} {R : Mem 64 → Prop} {mS : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hngNe : ps.nGroups ≠ 0#64)
    (hKindSgl : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl)
    (hColsM : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hUseB : useBetaDir = fcmpLeaf .gt .d bnorm2 0#64)
    (hmeS : DsOutMetaEq outS out0) (hregS : outS.partial_reg_hi = out0.partial_reg_hi)
    (hs4S : abS.s4Ws.length = 4) (ha2S : abS.a2Ws.length = 4)
    (hv1S : abS.vloWs.length = ab0.vloWs.length) (hv2S : abS.vhiWs.length = ab0.vhiWs.length)
    (hcnS : abS.cnWs.length = ab0.cnWs.length) (hscrS : abS.scrBs = ab0.scrBs)
    (hmS : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr outS ⋆ DsAuxMem out0 abS ⋆ R) mS)
    (hScaleOk : fcmpLeaf .gt .d bnorm2 0#64 = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
        ∃ uVec : RVec P.p,
          rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (uVec c)) ≤
            ratSq (P.gWeight ⟨g.toNat, hg⟩) ∧
          ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
            ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
              (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
              f64IsFinite uj = true ∧ f64ValRat uj = uVec c)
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
    wp Γ Q X (dsSglGenFinalSub probPtr betaPtr thetaPtr outPtr ps.n g0Bv g1Bv
      out0.pS4 out0.pA2_4 useBetaDir scale) mS := by
  unfold dsSglGenFinalSub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [f64, i64])
        (fun (h2Hi, j, ()) mL =>
          g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat ∧
          (∀ c : Nat, g0Bv.toNat ≤ c → c < j.toNat → ValidatedColX pb ps.n.toNat c) ∧
          (f64IsFinite h2Hi = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
              ∀ uVec : RVec P.p,
                (fcmpLeaf .gt .d bnorm2 0#64 = true →
                  ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
                    ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                      (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
                      f64IsFinite uj = true ∧ f64ValRat uj = uVec c) →
                (fcmpLeaf .gt .d bnorm2 0#64 ≠ true → ∀ c : Fin P.p, uVec c = 0) →
                ∃ cVec : RVec P.p,
                  rangeSum g0Bv.toNat j.toNat cVec ≤ f64ValRat h2Hi ∧
                  ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j.toNat →
                    ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                      (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
                        P.penCoord c z + cVec c) ∧
          ∃ (outL : BwenDsOutStruct) (abL : DsAuxBufs),
            DsOutMetaEq outL out0 ∧ outL.partial_reg_hi = out0.partial_reg_hi ∧
            abL.s4Ws.length = 4 ∧ abL.a2Ws.length = 4 ∧
            abL.vloWs.length = ab0.vloWs.length ∧ abL.vhiWs.length = ab0.vhiWs.length ∧
            abL.cnWs.length = ab0.cnWs.length ∧ abL.scrBs = ab0.scrBs ∧
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
              BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL)
        (fun (_, j, ()) _ => g1Bv.toNat - j.toNat)
        (fun Jl hJl => by
          sym => fsteps_nogrp; tactic =>
            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            exact ⟨Nat.le_refl _, by omega, fun _ h1 h2 => by omega,
              fun _ P _ _ _ _ _ => ⟨fun _ => 0, by rw [rangeSum_empty, hz0]; decide,
                fun _ h1 h2 => by omega⟩,
              outS, abS, hmeS, hregS, hs4S, ha2S, hv1S, hv2S, hcnS, hscrS, hmS⟩)
        (fun Jl (h2Hi, j, ()) mL hinvL ihL => ?_)
      clear hmS
      rcases hinvL with ⟨hjLo, hjHi, hXdone, hH2Inv, outL, abL, hmeL, hregL,
        hs4L, ha2L, hv1L, hv2L, hcnL, hscrEq, hmL⟩
      have hmLU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
            outL.inv_1mc_hi, outL.ct_hi, outL.eta_n, outL.partial_conj_hi, outL.partial_reg_hi,
            outL.pS4, outL.pA2_4, outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
            outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
          DsAuxMem out0 abL ⋆ R) mL := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords
          BwenDsOutMem BwenDsOutStruct.toWords at hmL
        simp only [hngNe, ↓reduceIte] at hmL; exact sep_cast hmL (by ac_rfl)
      clear hmL
      sym =>
        fsteps_nogrp
        · fstep
          ftactic =>
            have hmL : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
              simp only [hngNe, ↓reduceIte]; exact sep_cast hmLU (by ac_rfl)
            have hjLt : j.toNat < g1Bv.toNat := by assumption
            have hJcnt : ∀ cnt : BitVec 64,
                (cnt = 4#64 ∨ cnt = 1#64) ∧ j.toNat + cnt.toNat ≤ g1Bv.toNat → J (cnt, ()) mL := by
              rintro cnt ⟨hcntCases, hcntBound⟩
              have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
              apply hJ (cnt, ()) mL
              sym =>
                fsteps_nogrp
                fstep
                ftactic =>
                  have hJafterDot : ∀ (s4N a2N : List (BitVec 64)) (mD : Mem 64),
                      s4N.length = 4 → a2N.length = 4 →
                      (∀ t : Nat, t < cnt.toNat →
                        DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t)
                          (s4N.getD t 0#64) (a2N.getD t 0#64)) →
                      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                        BwenDsOutMem outPtr outL ⋆
                        DsAuxMem out0 { abL with s4Ws := s4N, a2Ws := a2N } ⋆ R) mD →
                      J () mD := by
                    intro s4N a2N mD hs4NL ha2NL hDotOk hmD
                    apply hJ () mD
                    have hDoneK : ∀ (h2K : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs)
                      (m2 : Mem 64),
                        DsOutMetaEq out2 out0 → out2.partial_reg_hi = out0.partial_reg_hi →
                        ab2.s4Ws.length = 4 → ab2.a2Ws.length = 4 →
                        ab2.vloWs.length = ab0.vloWs.length → ab2.vhiWs.length = ab0.vhiWs.length →
                        ab2.cnWs.length = ab0.cnWs.length → ab2.scrBs = ab0.scrBs →
                        (f64IsFinite h2K = true →
                          ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
                            ∀ uVec : RVec P.p,
                              (fcmpLeaf .gt .d bnorm2 0#64 = true →
                                ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val →
                                  c.val < P.g1 ⟨g.toNat, hg⟩ →
                                  ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                                    (unpackFloat .d scale)
                                      (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
                                    f64IsFinite uj = true ∧ f64ValRat uj = uVec c) →
                              (fcmpLeaf .gt .d bnorm2 0#64 ≠ true → ∀ c : Fin P.p, uVec c = 0) →
                              ∃ cVec : RVec P.p,
                                rangeSum g0Bv.toNat (j.toNat + cnt.toNat) cVec ≤ f64ValRat h2K ∧
                                ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j.toNat + cnt.toNat →
                                  ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                                    (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c -
                                      uVec c) * z ≤
                                      P.penCoord c z + cVec c) →
                        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                          BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 →
                        Jl (h2K, j + cnt, ()) m2 := by
                      intro h2K out2 ab2 m2 hme2 hreg2 hs42 ha22 hv12 hv22 hcn2 hscr2 hH22 hm2
                      have hjNext : (j + cnt).toNat = j.toNat + cnt.toNat :=
                        bv64_add_toNat j cnt (by omega)
                      have hmeas : g1Bv.toNat - (j + cnt).toNat < g1Bv.toNat - j.toNat := by
                        rw [hjNext]; rcases hcntCases with rfl | rfl <;> simp <;> omega
                      refine ihL (h2K, j + cnt, ()) m2 hmeas
                        ⟨by rw [hjNext]; omega, by rw [hjNext]; omega, fun c hc1 hc2 => ?_,
                         by rw [hjNext]; exact hH22,
                         out2, ab2, hme2, hreg2, hs42, ha22, hv12, hv22, hcn2, hscr2, hm2⟩
                      rw [hjNext] at hc2
                      by_cases hlt : c < j.toNat
                      · exact hXdone c hc1 hlt
                      · have ht : c - j.toNat < cnt.toNat := by omega
                        have hdx := (hDotOk (c - j.toNat) ht).1
                        rwa [show j.toNat + (c - j.toNat) = c by omega] at hdx
                    fsplit_wp (ds_sgl_gen_final_kloop_wp hAddHi hSubLo hSubHi hEncCache hCoordConj
                      hMeta hCtx hbetaL hngNe hColsM hCacheL hg0N hg1N hg1LeP' hUseB
                      hjLo hcntCases hcntBound hs4NL ha2NL hDotOk hH2Inv hmeL hregL
                      hv1L hv2L hcnL hscrEq hmD hFail hDoneK)
                  clear hJ
                  rcases hcntCases with rfl | rfl
                  · have h4n : (4#64).toNat = 4 := rfl
                    rw [h4n] at hcntBound
                    have hmD4 : (array64 out0.pS4 abL.s4Ws ⋆ array64 out0.pA2_4 abL.a2Ws ⋆
                        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                         BwenDsOutMem outPtr outL ⋆
                         (if out0.pCacheVlo = 0#64 then emp
                          else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                               array64 out0.pCacheCn abL.cnWs) ⋆
                         (if out0.pScreenOut = 0#64 then emp
                          else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)) mL := by
                      unfold DsAuxMem at hmL; exact sep_cast hmL (by ac_rfl)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call
                          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ())) rfl
                          (hDot4 (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ()) mL _ X
                            ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take (4 * ps.n.toNat),
                             thetaWs, abL.s4Ws, abL.a2Ws, _, hmD4,
                             fun mR hmR =>
                               ⟨probMem_col4_slice (R := array64 betaPtr betaWs ⋆
                                 array64 thetaPtr thetaWs ⋆
                                  BwenDsOutMem outPtr outL ⋆
                                  (if out0.pCacheVlo = 0#64 then emp
                                   else array64 out0.pCacheVlo abL.vloWs ⋆
                                     array64 out0.pCacheVhi abL.vhiWs ⋆
                                        array64 out0.pCacheCn abL.cnWs) ⋆
                                  (if out0.pScreenOut = 0#64 then emp
                                   else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)
                                  (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                                ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                  BwenDsOutMem outPtr outL ⋆
                                  (if out0.pCacheVlo = 0#64 then emp
                                   else array64 out0.pCacheVlo abL.vloWs ⋆
                                     array64 out0.pCacheVhi abL.vhiWs ⋆
                                        array64 out0.pCacheCn abL.cnWs) ⋆
                                  (if out0.pScreenOut = 0#64 then emp
                                   else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R,
                                 sep_cast hmR (by ac_rfl)⟩⟩,
                             by have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                                have h1 : (j.toNat + 4) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                                  Nat.mul_le_mul_right ps.n.toNat (by omega)
                                rw [Nat.add_mul, Nat.mul_comm ps.p.toNat] at h1
                                simp [List.length_take, List.length_drop]; omega,
                             hthL, hs4L, ha2L, hn58, fun ok4 s4' a2' mD hs4' ha2' hmD' hok4 => ?_⟩)
                        have hmDFull : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                            array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
                            DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R) mD := by
                          unfold DsAuxMem; exact sep_cast hmD' (by ac_rfl)
                        cases ok4
                        · have hmDU : (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi,
                            outL.rad_hi,
                              outL.tmp_lo, outL.tmp_hi, outL.inv_1mc_hi, outL.ct_hi, outL.eta_n,
                              outL.partial_conj_hi, outL.partial_reg_hi, outL.pS4, outL.pA2_4,
                              outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
                              outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
                              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                array64 thetaPtr thetaWs ⋆
                               DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R)) mD := by
                            unfold BwenDsOutMem BwenDsOutStruct.toWords at hmDFull
                            exact sep_cast hmDFull (by ac_rfl)
                          clear hmDFull hmD'
                          sym => fsteps_nogrp; tactic =>
                            let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
                            refine hFail outE { abL with s4Ws := s4', a2Ws := a2' } _
                              hmeL hregL hs4' ha2' hv1L hv2L hcnL hscrEq ?_
                            rw [dsAuxMem_eq_of_meta (out1 := outE) _ hmeL]
                            dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                              bwenErrDualNonfin]
                            framecalc
                        · sym => fsteps_nogrp; tactic =>
                            exact hJafterDot s4' a2' mD hs4' ha2'
                              (fun t ht => dsColDotNormOk_of_dot4 (hok4 rfl).2 t ht) hmDFull
                  · have h1n : (1#64).toNat = 1 := rfl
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
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call
                          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ())) rfl
                          (hDotNorm (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ()) mL _ X
                            ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat,
                             thetaWs, abL.s4Ws.getD 0 0#64, abL.a2Ws.getD 0 0#64, _, hmD1,
                             fun mR hmR =>
                               ⟨probMem_col1_slice_meta (R := array64 betaPtr betaWs ⋆
                                 array64 thetaPtr thetaWs ⋆
                                  BwenDsOutMem outPtr outL ⋆
                                    array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                                  array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
                                  (if out0.pCacheVlo = 0#64 then emp
                                   else array64 out0.pCacheVlo abL.vloWs ⋆
                                     array64 out0.pCacheVhi abL.vhiWs ⋆
                                        array64 out0.pCacheCn abL.cnWs) ⋆
                                  (if out0.pScreenOut = 0#64 then emp
                                   else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)
                                  (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                                ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                  BwenDsOutMem outPtr outL ⋆
                                  array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                                  array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
                                  (if out0.pCacheVlo = 0#64 then emp
                                   else array64 out0.pCacheVlo abL.vloWs ⋆
                                     array64 out0.pCacheVhi abL.vhiWs ⋆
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
                          exact sep_cast hmD' (by ac_rfl)
                        cases ok1
                        · have hmDU : (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi,
                            outL.rad_hi,
                              outL.tmp_lo, outL.tmp_hi, outL.inv_1mc_hi, outL.ct_hi, outL.eta_n,
                              outL.partial_conj_hi, outL.partial_reg_hi, outL.pS4, outL.pA2_4,
                              outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
                              outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
                              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                                array64 thetaPtr thetaWs ⋆
                               DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R)) mD := by
                            unfold BwenDsOutMem BwenDsOutStruct.toWords at hmDFull
                            exact sep_cast hmDFull (by ac_rfl)
                          clear hmDFull hmD'
                          sym => fsteps_nogrp; tactic =>
                            let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
                            refine hFail outE { abL with s4Ws := s4', a2Ws := a2' } _
                              hmeL hregL hs4' ha2' hv1L hv2L hcnL hscrEq ?_
                            rw [dsAuxMem_eq_of_meta (out1 := outE) _ hmeL]
                            dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                              bwenErrDualNonfin]
                            framecalc
                        · sym => fsteps_nogrp; tactic =>
                            refine hJafterDot s4' a2' mD hs4' ha2' (fun t ht => ?_) hmDFull
                            rw [h1n] at ht
                            have ht0 : t = 0 := by omega
                            subst ht0
                            rw [list_getD_set_eq (by omega), list_getD_set_eq (by omega)]
                            exact dsColDotNormOk_of_dot1 (hok1 rfl)
            clear hJ hmL
            sym =>
              fsteps_nogrp
              · tactic =>
                  have h4n : (4 : BitVec 64).toNat = 4 := rfl
                  exact ⟨Or.inl rfl, by change j.toNat + 4 ≤ g1Bv.toNat; omega⟩
              · tactic => exact ⟨Or.inr rfl, by change j.toNat + 1 ≤ g1Bv.toNat; omega⟩
        · -- Exit final loop (`j = g1`), `iv_is_finite(h2_hi) = true`
          tactic =>
              have hjEq : j.toNat = g1Bv.toNat := by omega
              have hh2F : f64IsFinite h2Hi = true :=
                (f64IsFinite_iff_expMask h2Hi).mpr (by assumption)
              let outF : BwenDsOutStruct := { outL with partial_conj_hi := h2Hi }
              refine hQ true outF abL _ hmeL hregL hs4L ha2L hv1L hv2L hcnL hscrEq ?_ fun _ =>
                ⟨hh2F, fun c hc1 hc2 => hXdone c (by omega) (by omega), fun P hVal hg => ?_⟩
              · rw [dsAuxMem_eq_of_meta (out1 := outF) abL hmeL]
                dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                  BwenDsOutStruct.toWords, outF]; simp only [hngNe, ↓reduceIte]; framecalc
              · have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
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
                by_cases hb : fcmpLeaf .gt .d bnorm2 0#64 = true
                · obtain ⟨uVec, huSq, huDet⟩ := hScaleOk hb P hVal hg
                  obtain ⟨cVec, hsumC, hbdC⟩ :=
                    hH2Inv hh2F P hVal hg uVec (fun _ => huDet) (fun h => absurd hb h)
                  rw [hjEq, hg0N, hg1N, hg0Eq, hg1Eq] at hsumC hbdC
                  exact groupSgl_infconv_blockConj P ⟨g.toNat, hg⟩ _ uVec cVec hkdEq huSq hbdC hsumC
                · obtain ⟨cVec, hsumC, hbdC⟩ :=
                    hH2Inv hh2F P hVal hg (fun _ => 0) (fun h => absurd h hb) (fun _ _ => rfl)
                  rw [hjEq, hg0N, hg1N, hg0Eq, hg1Eq] at hsumC hbdC
                  have h0sq : rangeSum (p :=
                    P.p) (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun _ => ratSq 0) ≤
                      ratSq (P.gWeight ⟨g.toNat, hg⟩) := by
                    have h0 : rangeSum (p :=
                      P.p) (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun _ => ratSq 0) = 0 := by
                      unfold rangeSum ratSq
                      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> simp),
                        finSum_zero]
                    rw [h0]; exact ratSq_nonneg _
                  exact groupSgl_infconv_blockConj P ⟨g.toNat, hg⟩ _ (fun _ =>
                    0) cVec hkdEq h0sq hbdC hsumC
        · -- Exit final loop (`j = g1`), `iv_is_finite(h2_hi) = false`
          tactic =>
              let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
              refine hFail outE abL _ hmeL hregL hs4L ha2L hv1L hv2L hcnL hscrEq ?_
              rw [dsAuxMem_eq_of_meta (out1 := outE) abL hmeL]
              dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                BwenDsOutStruct.toWords, outE, bwenErrDualNonfin]; simp only [hngNe, ↓reduceIte]
              framecalc

private theorem ds_sgl_gen_br1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jscale : Cont [f64]}
    {probPtr g betaPtr thetaPtr outPtr bnorm2 bnorm g0Bv g1Bv gwW : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hNextDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hMeta : ValidatedMeta ps pb) (hbetaL : betaWs.length = ps.p.toNat) (hngNe : ps.nGroups ≠ 0#64)
    (hAllCols : ∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true) (hgwEq : gwW =
      pb.gWws.getD g.toNat 0#64)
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
      Jscale (scale, ()) mS) :
    wp Γ Q X (dsSglGenBr1Sub betaPtr g0Bv g1Bv gwW (Jscale, ()) bnorm) mem := by
  unfold dsSglGenBr1Sub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  sym =>
    fstep
    ftactic =>
      have hJscale : ∀ sc0 : BitVec 64, J (sc0, ()) mem := fun sc0 => by
        apply hJ (sc0, ()) mem
        sym =>
          fsteps_nogrp
          ftactic =>
            -- `while (tries < 6u)` (purely heuristic scale search; verified by `usq_chk` loop
            -- after!)
            refine wp_while_break_state (brkTs := [f64, i32]) (lpTs := [f64, i32])
              (fun x => x) (fun (scB, _, ()) mB => mB = mem)
              (fun x => x) (fun (_, tr, ()) => 6 - tr.toNat)
              (fun (_, tr, ()) mL => mL = mem ∧ tr.toNat ≤ 6)
              (fun _ (scB, _, ()) mB hmB => by
                subst mB
                -- Verification loop `usq_chk`!
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv_same (ts := [f64, i64])
                      (fun (usq, j, ()) =>
                        g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat ∧
                        (f64IsFinite usq = true →
                          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                            ∃ uVec : RVec P.p,
                              rangeSum g0Bv.toNat j.toNat (fun c => ratSq (uVec c)) ≤
                                f64ValRat usq ∧
                              ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j.toNat →
                                ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                                  (unpackFloat .d scB) (unpackFloat .d (betaWs.getD c.val 0#64)))
                                    uj →
                                  f64IsFinite uj = true ∧ f64ValRat uj = uVec c))
                      (fun (_, j, ()) => g1Bv.toNat - j.toNat)
                      (fun Jc hJc => by
                        sym => fsteps_nogrp; tactic =>
                          have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                          exact ⟨Nat.le_refl _, by omega, fun _ P _ =>
                            ⟨fun _ => 0, by rw [rangeSum_empty, hz0]; decide,
                             fun _ h1 h2 => by omega⟩⟩)
                      (fun Jc (usq, j, ()) hinvC ihC => ?_)
                    rcases hinvC with ⟨hjLo, hjHi, hUsqInv⟩
                    sym =>
                      fsteps_nogrp
                      · fcall hMulHi; rename_i uj2 hUj2
                        fsteps_nogrp
                        fcall hAddHi; rename_i usqN hUsqN
                        fsteps_nogrp
                        · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
                        · tactic =>
                            have hjLt : j.toNat < g1Bv.toNat := by assumption
                            have hj1 := bv64_add1_toNat j (by omega)
                            refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, fun hUNF P hVal => ?_⟩
                            obtain ⟨husqF, huj2F, haddLe⟩ := hUsqN hUNF
                            obtain ⟨hujF, _, hmulLe⟩ := hUj2 huj2F
                            obtain ⟨uPrev, hsumP, hbdP⟩ := hUsqInv husqF P hVal
                            have hPp := hVal.2.1
                            let uNext : RVec P.p := fun c =>
                              if c.val = j.toNat then f64ValRat r else uPrev c
                            refine ⟨uNext, ?_, fun c hc1 hc2 uj' hrel' => ?_⟩
                            · rw [hj1]
                              have hst := rangeSum_update (p := P.p) (g0 := g0Bv.toNat)
                                (j := j.toNat) (by omega) (by omega)
                                (fun c => ratSq (uPrev c)) (ratSq (f64ValRat r))
                              have hcongr : rangeSum g0Bv.toNat (j.toNat + 1) (fun c =>
                                ratSq (uNext c)) =
                                  rangeSum g0Bv.toNat (j.toNat + 1)
                                    (fun c =>
                                      if c.val =
                                        j.toNat then ratSq (f64ValRat r) else ratSq (uPrev c)) :=
                                rangeSum_congr fun c _ _ => by dsimp only [uNext]; split <;> rfl
                              have hsqLe : ratSq (f64ValRat r) ≤ f64ValRat uj2 := by
                                unfold ratSq; exact hmulLe
                              rw [hcongr, hst]; grind
                            · rw [hj1] at hc2
                              dsimp only [uNext]
                              by_cases heq : c.val = j.toNat
                              · simp only [heq, ↓reduceIte]
                                have hgb : betaWs[j.toNat]'(by omega) = betaWs.getD c.val 0#64 :=
                                  getElem_eq_getD betaWs 0#64 (by omega) heq.symm
                                have hrelR : floatResultRel .d (UnpackedFloat.mul .binary64
                                    (unpackFloat .d scB) (unpackFloat .d (betaWs.getD c.val 0#64)))
                                      r := by
                                  rw [← hgb]; assumption
                                have heqU : uj' = r :=
                                  floatResultRel_unique_of_finite hrel' hrelR hujF
                                rw [heqU]; exact ⟨hujF, rfl⟩
                              · simp only [heq, ↓reduceIte]; exact hbdP c hc1 (by omega) uj' hrel'
                      · fcall hSqrtHi; rename_i unormChk hUnormChk
                        fsteps
                        · tactic =>
                            have hmPack : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                              array64 thetaPtr thetaWs ⋆
                                BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
                              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                                BwenDsOutStruct.toWords
                              simp only [hngNe, ↓reduceIte]; exact sep_cast hmU0 (by ac_rfl)
                            have hjEq : j.toNat = g1Bv.toNat := by omega
                            have hunF : f64IsFinite unormChk = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            have hunLe : f64ValRat unormChk ≤ f64ValRat gwW :=
                              (fcmpLeaf_eq_rat_le hunF (hgwEq ▸ hgwF)).mp (by assumption)
                            obtain ⟨husqF, _, hunNN, hunSq⟩ := hUnormChk hunF
                            refine hJfinal scB out0 ab0 mem (dsOutMetaEq_refl out0) rfl hs4L0 ha2L0
                              rfl rfl rfl rfl hmPack fun _ P hVal hg => ?_
                            obtain ⟨uVec, hsumU, hbdU⟩ := hUsqInv husqF P hVal
                            have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                            have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                            have hngPos : ps.nGroups.toNat > 0 := by
                              have : ps.nGroups.toNat ≠ 0 := fun h =>
                                hngNe (BitVec.eq_of_toNat_eq h); omega
                            have hG2 :=
                              hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                (by have := hVal.2.2.1; omega)
                            have hgwP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
                              rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2
                            rw [hjEq, hg0N, hg1N, hg0Eq, hg1Eq] at hsumU hbdU
                            exact ⟨uVec, Rat.le_trans hsumU (Rat.le_trans hunSq
                              (ratSq_le_of_le_nonneg hunNN (hgwP ▸ hunLe))), hbdU⟩
                        all_goals tactic =>
                          have hmPack : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                            array64 thetaPtr thetaWs ⋆
                              BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
                            unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                              BwenDsOutStruct.toWords
                            simp only [hngNe, ↓reduceIte]; exact sep_cast hmU0 (by ac_rfl)
                          refine hJfinal 0#64 out0 ab0 mem (dsOutMetaEq_refl out0) rfl hs4L0 ha2L0
                            rfl rfl rfl rfl hmPack fun _ P hVal hg =>
                              ⟨fun _ => 0, ?_, fun c hc1 hc2 uj hrel => ?_⟩
                          · have h0 : rangeSum (p :=
                              P.p) (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun _ => ratSq 0) =
                                0 := by
                              unfold rangeSum ratSq
                              rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by
                                split <;> simp), finSum_zero]
                            rw [h0]; exact ratSq_nonneg _
                          · have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                            have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                            dsimp only at hg0Eq hg1Eq
                            have hbf := (hAllCols c.val (by omega) (by omega)).2.1
                            exact floatResultRel_mul_zero_left hbf hrel)
              (fun _ _ (scT, tr, ()) mL _ ihT ⟨hmL, htrLe⟩ => by
                subst hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_loop_inv_same (ts := [f64, i64])
                        (fun (_, j, ()) => g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat)
                        (fun (_, j, ()) => g1Bv.toNat - j.toNat)
                        (fun Jt hJt => by sym => fsteps_nogrp; tactic =>
                          exact ⟨Nat.le_refl _, by omega⟩)
                        (fun Jt (_, j, ()) hinvT ihT2 => ?_)
                      sym =>
                        fsteps_nogrp
                        · fcall hMulHi; rename_i _ _
                          fsteps_nogrp
                          fcall hAddHi; rename_i _ _
                          fsteps_nogrp
                          · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
                          · tactic =>
                              have hj1 := bv64_add1_toNat j (by omega)
                              exact ⟨by rw [hj1]; omega, by rw [hj1]; omega⟩
                        · fcall hSqrtHi; rename_i _ _
                          fsteps
                          all_goals ftactic =>
                            first
                            | (guard_target = _ = _; exact rfl)
                            | (sym =>
                                fcall hDivLo; rename_i _ _
                                fsteps_nogrp
                                fcall hMulLo; rename_i _ _
                                fsteps_nogrp
                                fcall hNextDn; rename_i _ _
                                fsteps_nogrp
                                · tactic =>
                                    have h6 : (6 : BitVec 32).toNat = 6 := rfl
                                    have h1_32 : (1 : BitVec 32).toNat = 1 := rfl
                                    have h1 : (tr + 1).toNat = tr.toNat + 1 := by
                                      rw [BitVec.toNat_add, h1_32]; omega
                                    rw [h1]; omega
                                · tactic =>
                                    have h6 : (6 : BitVec 32).toNat = 6 := rfl
                                    have h1_32 : (1 : BitVec 32).toNat = 1 := rfl
                                    have h1 : (tr + 1).toNat = tr.toNat + 1 := by
                                      rw [BitVec.toNat_add, h1_32]; omega
                                    exact ⟨rfl, by rw [h1]; omega⟩)
                  · tactic => exact rfl)
              (fun _ _ _ _ => by sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _⟩)
      clear hJ
      sym =>
        fsteps_nogrp
        all_goals tactic => exact hJscale _

public theorem bwen_ds_sgl_gen_eval_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hNextDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec) :
    ∀ xs m Q X, bwenDsSglGenEvalSpec xs m Q X →
      Func.wp Γ bwen_ds_sgl_gen_eval_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, bnorm2, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL, hgLt, hngNe,
     hKindSgl, hColsM, hs4L0, ha2L0, hCacheL, hQ⟩
  unfold Func.wp bwen_ds_sgl_gen_eval_body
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
  have hgwNN : 0 ≤ f64ValRat (pb.gWws.getD g.toNat 0#64) := hgInfo.2.2.2.2
  let g0Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat]'(by omega))
  let g1Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat + 1]'(by omega))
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
  have hg0Lt1' : g0Bv.toNat < g1Bv.toNat := by
    rw [hg0N, hg1N]; unfold psGrpStart psGrpEnd; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
    exact hg0Lt1
  have hg1LeP' : g1Bv.toNat ≤ ps.p.toNat := by
    rw [hg1N]; unfold psGrpEnd; simp only [hF0, Bool.false_eq_true, ↓reduceIte]; exact hg1LeP
  have hgwEq : gwW = pb.gWws.getD g.toNat 0#64 := getElem_eq_getD _ 0#64 (by omega) rfl
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  have hmU0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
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
    simp only [hngNe, ↓reduceIte] at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  -- Step `g0 = bwen_ds_grp_start`, `g1 = bwen_ds_grp_end`, `gw = bwen_ds_grp_weight` ->
  -- `dsSglGenMainSub`
  suffices hMain : wp Γ Q X
    (dsSglGenMainSub probPtr betaPtr thetaPtr bnorm2 outPtr ps.n g0Bv g1Bv gwW) mem by
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i64]) (fun (v, ()) m' => m' = mem ∧ v = g0Bv)
          (fun _ (v, ()) m' ⟨hm', hv⟩ => by
            subst m'; subst v
            refine wp_join_group (ts := [i64]) (fun (v, ()) m' => m' = mem ∧ v = g1Bv)
              (fun _ (v, ()) m' ⟨hm', hv⟩ => by
                subst m'; subst v
                refine wp_join_group (ts := [f64]) (fun (v, ()) m' => m' = mem ∧ v = gwW)
                  (fun _ (v, ()) m' ⟨hm', hv⟩ => by subst m'; subst v; exact hMain)
                  (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
              (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
          (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)
  unfold dsSglGenMainSub
  -- Join `J (scale, ()) mS` after `if (use_beta_dir) ... else ...` -> final 4-col `h2_hi` loop!
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [f64])
        (fun (scale, ()) mS => ∃ (outS : BwenDsOutStruct) (abS : DsAuxBufs),
          DsOutMetaEq outS out0 ∧ outS.partial_reg_hi = out0.partial_reg_hi ∧
          abS.s4Ws.length = 4 ∧ abS.a2Ws.length = 4 ∧
          abS.vloWs.length = ab0.vloWs.length ∧ abS.vhiWs.length = ab0.vhiWs.length ∧
          abS.cnWs.length = ab0.cnWs.length ∧ abS.scrBs = ab0.scrBs ∧
          (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
            BwenDsOutMem outPtr outS ⋆ DsAuxMem out0 abS ⋆ R) mS ∧
          (fcmpLeaf .gt .d bnorm2 0#64 = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
              ∃ uVec : RVec P.p,
                rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (uVec c)) ≤
                  ratSq (P.gWeight ⟨g.toNat, hg⟩) ∧
                ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
                  ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                    (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
                    f64IsFinite uj = true ∧ f64ValRat uj = uVec c))
        (fun _ (scale, ()) mS ⟨outS, abS, hmeS, hregS, hs4S, ha2S, hv1S, hv2S, hcnS, hscrS, hmS,
          hScaleOk⟩ => by
          fsplit_wp (ds_sgl_gen_final_wp hAddHi hSubLo hSubHi hDotNorm hDot4 hEncCache hCoordConj
            hMeta hCtx hbetaL hngNe hKindSgl (fun c hc1 hc2 => hColsM c (by omega) (by omega))
            hCacheL hg0N hg1N hg0Lt1' hg1LeP' rfl hmeS hregS hs4S ha2S hv1S hv2S hcnS hscrS hmS
              hScaleOk hQ))
        (fun Jscale hJscale => by
          have hJfinal : ∀ (scale : BitVec 64) (outS : BwenDsOutStruct) (abS : DsAuxBufs)
            (mS : Mem 64),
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
              Jscale (scale, ()) mS :=
                fun scale outS abS mS hmeS hregS hs4S ha2S hv1S hv2S hcnS hscrS hmS hScaleOk =>
            hJscale (scale, ()) mS ⟨outS, abS, hmeS, hregS, hs4S, ha2S, hv1S, hv2S, hcnS, hscrS,
              hmS, hScaleOk⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                fsplit_wp (ds_sgl_gen_br1_wp hAddHi hMulLo hMulHi hDivLo hNextDn hSqrtHi
                  hMeta hbetaL hngNe hColsM hs4L0 ha2L0 hg0N hg1N hg0Lt1' hg1LeP'
                  hgwF hgwEq hmU0 hJfinal)
            · ftactic =>
                have hBF : fcmpLeaf .gt .d bnorm2 0#64 = false := by assumption
                have hColsM' : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
                    ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64) :=
                  fun c hc1 hc2 => hColsM c (by omega) (by omega)
                fsplit_wp
                  (SglGenBr2.ds_sgl_gen_br2_wp hAddHi hSubLo hSubHi hMulHi hDivLo hNextDn hSqrtHi
                  hDotNorm hEncCache hCoordConj hMeta hCtx hngNe hKindSgl hColsM'
                  hs4L0 ha2L0 hCacheL hg0N hg1N hg0Lt1' hg1LeP' hgwF hgwEq hBF hmU0 hJfinal hQ))

#assert_std3 bwen_ds_sgl_gen_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGen
