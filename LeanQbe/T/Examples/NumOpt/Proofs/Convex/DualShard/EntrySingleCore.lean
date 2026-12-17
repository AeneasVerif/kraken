/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntryWorkerReduce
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
# `NumOpt.Proofs.DualShard.EntrySingleCore`: Single-Call Checker Core & Epilogue WP Proof
  (`<= std3`)

Verifies `bwen_dual_shard_check_single_bytes` (`bwen_dual_shard.h`) with `0` `sorry` and `0`
`maxHeartbeats` overrides, establishing `BwenDsSingleWitness` (`decodeProbWords pws = some P` +
`UnifiedCertWitness`) directly!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingleCore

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
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Single-Call Weak-Duality Bridge -/

private theorem unifiedCertWitness_of_single
    {ps : BwenProbStruct} {pbuf : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)}
      {tolBits dLo pHi gapHi dualFitLo fitHi omegaHi regHi : BitVec 64}
    (hVal : ValidatedProb ps pbuf P)
    (hbetaL : betaWs.length = ps.p.toNat)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hdLoF : f64IsFinite dLo = true) (hpHiF : f64IsFinite pHi = true)
    (hgapF : f64IsFinite gapHi = true) (hgapNN : 0 ≤ f64ValRat gapHi)
    (hgapLe : f64ValRat gapHi ≤ f64ValRat tolBits)
    (hsubGap : f64ValRat pHi - f64ValRat dLo ≤ f64ValRat gapHi)
    (hdLoSub : f64ValRat dLo ≤ f64ValRat dualFitLo - f64ValRat omegaHi)
    (hpHiAdd : f64ValRat fitHi + f64ValRat regHi ≤ f64ValRat pHi)
    (hDualFit : f64ValRat dualFitLo ≤ dot P.y (fun i => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (n := P.n) (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
    (hPrimalFit : (1 / 2) * normSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64))) ≤
      f64ValRat fitHi)
    (hBetaCols : ∀ j : Nat, j < ps.p.toNat → ColBoxFeas pbuf j (betaWs.getD j 0#64))
    (hBlock : (ps.nGroups = 0#64 ∧ BwenSliceCertified P betaWs thetaWs 0 ps.p.toNat omegaHi regHi) ∨
              GroupSliceCertified P betaWs thetaWs 0 (psEffNg ps) omegaHi regHi) :
    UnifiedCertWitness P betaWs tolBits dLo pHi gapHi := by
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPp := hVal.2.1
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true :=
    fun j => (hBetaCols j.val (by omega)).1
  have hBoxFeas : P.BoxFeas β := fun j => by
    obtain ⟨_, loO, hiO, hdl, hdh, hloS, hhiS⟩ := hBetaCols j.val (by omega)
    have hloEq := Option.some.inj (hdl.symm.trans (hC j).2.2.2.2.2.2.1)
    have hhiEq := Option.some.inj (hdh.symm.trans (hC j).2.2.2.2.2.2.2)
    exact ⟨hloEq ▸ hloS, hhiEq ▸ hhiS⟩
  refine ⟨by omega, htolF, htolNN, hdLoF, hpHiF, hgapF, hgapNN, hgapLe, hsubGap, hBetaFin, ?_⟩
  rcases hBlock with ⟨hng0, _, _, ⟨cVec, hBdC, hSumC⟩, hRegB⟩ | hGrp
  · have hng0P : P.ng = 0 := by
      have hngEq := hVal.2.2.1
      have h0 : ps.nGroups.toNat = 0 := by rw [hng0]; rfl
      omega
    have hEff1 : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hng0P]
    have hP0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hng0P
    have hG0 : ∀ g : Fin P.effNg, P.g0 g = 0 ∧ P.g1 g = P.p ∧ P.gKind g = .bwen := fun g => by
      have hg0v : g.val = 0 := by omega
      have h0eq : g.castSucc = ⟨0, by omega⟩ := Fin.ext hg0v
      have h1eq : g.succ = ⟨P.effNg, by omega⟩ := Fin.ext (by simp [Fin.succ, hg0v, hEff1])
      exact ⟨by unfold UnifiedProb.g0; rw [h0eq]; exact hP0.1,
             by unfold UnifiedProb.g1; rw [h1eq]; exact hP0.2.1,
             (hP0.2.2 g).1⟩
    let sβ : Fin P.effNg → Rat := fun g =>
      rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1
    let C : Fin P.effNg → Rat := fun _ => f64ValRat omegaHi
    refine ⟨sβ, θ, C, hBoxFeas, ?_, ?_, ?_, ?_⟩
    · intro g
      have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
        (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
      refine ⟨by dsimp only [sβ]; grind, ?_⟩
      dsimp only [sβ, ratSq]
      let x := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
      change x ≤ (x + 1) * (x + 1)
      have hsq : 0 ≤ x * x := Rat.mul_nonneg hnn hnn
      have hexp : (x + 1) * (x + 1) = x * x + x + x + 1 := by
        rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.one_mul, Rat.mul_one]; grind
      grind
    · unfold UnifiedProb.unifiedObj
      have hfs : finSum (fun g : Fin P.effNg => P.blockPen g β (sβ g)) ≤ f64ValRat regHi := by
        have h1 : finSum (fun g : Fin P.effNg => P.blockPen g β (sβ g)) =
            P.blockPen ⟨0, by omega⟩ β (sβ ⟨0, by omega⟩) := by
          rw [finSum_eq_foldl_range _ (fun k =>
            if hk : k < P.effNg then P.blockPen ⟨k, hk⟩ β (sβ ⟨k, hk⟩) else 0)
            (fun i => by simp [i.isLt])]
          have hRng : List.range P.effNg = [0] := by rw [hEff1]; rfl
          rw [hRng]; simp [show 0 < P.effNg by omega, Rat.zero_add]
        rw [h1]; obtain ⟨hg0, hg1, hkd⟩ := hG0 ⟨0, by omega⟩
        unfold UnifiedProb.blockPen; simp only [hkd, hg0, hg1]; rwa [hPp] at hRegB
      grind
    · have hfs : finSum C = f64ValRat omegaHi := by
        rw [finSum_eq_foldl_range _ (fun _ => f64ValRat omegaHi) (fun _ => rfl), hEff1]
        simp [List.range_succ, Rat.zero_add]
      rw [hfs]; grind
    · intro g
      obtain ⟨hg0, hg1, hkd⟩ := hG0 g
      have h1 := P.blockConj_bwen g (P.xtVec θ) cVec (Or.inl hkd)
        (fun j h1 h2 z hl hh => hBdC j (by omega) (by omega) z hl hh)
      exact blockConjBound_mono h1 (by rw [hg0, hg1]; rwa [hPp] at hSumC)
  · have hEffEq := psEffNg_eq_of_val hVal
    obtain ⟨_, _, ⟨cGrp, hcbGrp, hSumC⟩, ⟨sβ, hNB0, hSumR⟩⟩ := hGrp
    refine ⟨sβ, θ, cGrp, hBoxFeas,
      fun g => hNB0 g (Nat.zero_le _) (by omega),
      by unfold UnifiedProb.unifiedObj; rw [hEffEq, rangeSum_full] at hSumR; grind,
      by rw [hEffEq, rangeSum_full] at hSumC; grind,
      fun g => hcbGrp g (Nat.zero_le _) (by omega)⟩

public section

c0_subexpr! dsSingleCoreSub from bwen_dual_shard_check_single_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0]

end

private c0_subexpr! dsSingleGrpLoopSub from bwen_dual_shard_check_single_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0,
   to_call, to_jnz, jnzT, to_group, entry, to_jnz, jnzF, to_group]

private c0_subexpr! dsSingleAfterDualSub from bwen_dual_shard_check_single_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0,
   to_call, to_jnz, jnzT, to_group, body 0]

private c0_subexpr! dsSinglePostFinSub from bwen_dual_shard_check_single_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0,
   to_call, to_jnz, jnzT, to_group, body 0,
   after_call "bwen_ds_finalize_gap"]

private c0_subexpr! dsSingleEpilogueSub from bwen_dual_shard_check_single_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0,
   to_call, to_jnz, jnzT, to_group, body 0,
   to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_call, to_group, body 0]

private theorem ds_single_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr nBv pBv : BitVec 64} {okF : Bool} {outE : BwenDsOutStruct}
    {R : Mem 64 → Prop} {mE : Mem 64}
    (hm : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv,
      pBv] ⋆
        BwenDsOutMem (workPtr + 168#64) outE ⋆ R) mE)
    (hK : ∀ m' : Mem 64,
        (array64 workPtr [if okF then 1#64 else 0#64, outE.D_lo, outE.P_hi, outE.gap_hi,
          outE.errCode, outE.screenedCount, nBv, pBv] ⋆
          BwenDsOutMem (workPtr + 168#64) outE ⋆ R) m' →
        Q (if okF then 1#64 else 0#64, ()) m') :
    wp Γ Q X (dsSingleEpilogueSub workPtr (workPtr + 168#64) okF) mE := by
  unfold dsSingleEpilogueSub
  let rc : BitVec 64 := if okF then 1#64 else 0#64
  obtain ⟨Rw, hRw, hmW⟩ :
      ∃ Rw : Mem 64 → Prop,
        Rw = (array64 (workPtr + 200#64) [outE.tmp_lo, outE.tmp_hi, outE.inv_1mc_hi, outE.ct_hi,
          outE.eta_n, outE.partial_conj_hi, outE.partial_reg_hi] ⋆
          array64 (workPtr + 256#64) [outE.pS4, outE.pA2_4, outE.pCacheVlo, outE.pCacheVhi,
            outE.pCacheCn, outE.pScreenOut, outE.screenBase] ⋆ R) ∧
        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
         array64 (workPtr + 168#64) [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi] ⋆
         array64 (workPtr + 312#64) [outE.certified, outE.screenedCount, outE.errCode] ⋆
           Rw) mE := by
    refine ⟨_, rfl, ?_⟩
    rw [dsOutMem_split4] at hm
    have ha1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
    have ha2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
    have ha3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
    rw [ha1, ha2, ha3] at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  refine wp_step_val rc (fun _ _ => by
    cases okF <;> (sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)) fun _ => ?_
  sym => fsteps_nogrp; ftactic =>
  refine wp_step_grp0
    (array64 workPtr [rc, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
     array64 (workPtr + 168#64) [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi] ⋆
     array64 (workPtr + 312#64) [outE.certified, outE.screenedCount, outE.errCode] ⋆ Rw)
    (fun _ _ => by sym => fsteps; tactic =>
      dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
    fun _ m1 hm1 => ?_
  clear hmW; sym => fsteps_nogrp; ftactic =>
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
     array64 (workPtr + 168#64) [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi] ⋆
     array64 (workPtr + 312#64) [outE.certified, outE.screenedCount, outE.errCode] ⋆ Rw)
    (fun _ _ => by sym => fsteps; tactic =>
      dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
    fun _ m2 hm2 => ?_
  clear hm1; sym => fsteps_nogrp; ftactic =>
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, outE.P_hi, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
     array64 (workPtr + 168#64) [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi] ⋆
     array64 (workPtr + 312#64) [outE.certified, outE.screenedCount, outE.errCode] ⋆ Rw)
    (fun _ _ => by sym => fsteps; tactic =>
      dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
    fun _ m3 hm3 => ?_
  clear hm2; sym => fsteps_nogrp; ftactic =>
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, outE.P_hi, outE.gap_hi, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
     array64 (workPtr + 168#64) [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi] ⋆
     array64 (workPtr + 312#64) [outE.certified, outE.screenedCount, outE.errCode] ⋆ Rw)
    (fun _ _ => by sym => fsteps; tactic =>
      dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
    fun _ m4 hm4 => ?_
  clear hm3; sym => fsteps_nogrp; ftactic =>
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, 0#64, nBv, pBv] ⋆
     array64 (workPtr + 168#64) [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi] ⋆
     array64 (workPtr + 312#64) [outE.certified, outE.screenedCount, outE.errCode] ⋆ Rw)
    (fun _ _ => by sym => fsteps; tactic =>
      dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
    fun _ m5 hm5 => ?_
  clear hm4; sym => fsteps_nogrp; ftactic =>
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount, nBv,
      pBv] ⋆
     array64 (workPtr + 168#64) [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi] ⋆
     array64 (workPtr + 312#64) [outE.certified, outE.screenedCount, outE.errCode] ⋆ Rw)
    (fun _ _ => by sym => fsteps; tactic => framecalc)
    fun _ m6 hm6 => ?_
  clear hm5
  have hmDone : (array64 workPtr [rc, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode,
    outE.screenedCount, nBv, pBv] ⋆
      BwenDsOutMem (workPtr + 168#64) outE ⋆ R) m6 := by
    rw [hRw] at hm6; rw [dsOutMem_split4]
    have ha1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
    have ha2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
    have ha3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
    rw [ha1, ha2, ha3]; exact sep_cast hm6 (by ac_rfl)
  cases okF
  · sym => fsteps; tactic => exact hmDone
  · sym => fsteps; tactic => exact hmDone


private theorem ds_single_post_fin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr scrBuf : BitVec 64}
    {doScr okF : Bool} {pb cb wb : List UInt8}
    {certHdr betaWs thetaWs s4Ws a2Ws vloWs vhiWs cnWs w2n' : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out5 : BwenDsOutStruct}
    {R Rtail' : Mem 64 → Prop} {m9 : Mem 64}
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hw2n' : w2n'.length = 2 * ps1.n.toNat)
    (hs4L : s4Ws.length = 4) (ha2L : a2Ws.length = 4)
    (hCacheLs : doScr = true → vloWs.length = ps1.p.toNat ∧ vhiWs.length = ps1.p.toNat ∧
      cnWs.length = ps1.p.toNat)
    (hscrGeP : doScr = true → ps1.p.toNat ≤ scrBs0.length)
    (hscrBufEq : doScr = true →
      scrBuf = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64)
    (hpCache5 : doScr = true →
      out5.pCacheVlo = workPtr + (400#64 + 2#64 * ps1.n * 8#64) ∧
      out5.pCacheVhi = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64 ∧
      out5.pCacheCn = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64)
    (hOkWitness : okF = true → ∀ (outE : BwenDsOutStruct) (wb' : List UInt8),
      wb'.take 64 =
        bytes64 [1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount, ps1.n,
          ps1.p] →
      outE.D_lo = out5.D_lo → outE.P_hi = out5.P_hi →
      outE.gap_hi = out5.gap_hi → outE.errCode = out5.errCode →
      BwenDsSingleWitness pb cb wb')
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' vlo' vhi' cn' w2n' : List (BitVec 64)) (scr' : List (BitVec 8)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 →
        (doScr = true → vlo'.length = ps1.p.toNat ∧ vhi'.length = ps1.p.toNat ∧
          cn'.length = ps1.p.toNat) →
        w2n'.length = 2 * ps1.n.toNat → scr'.length = scrBs0.length →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
          array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) w2n' ⋆
          (if doScr then
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vlo' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhi' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cn' ⋆
            array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scr'
           else emp) ⋆ Rtail') m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hm9Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
        array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) out5 ⋆
        array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
        array64 (workPtr + 400#64) w2n' ⋆
        (if doScr then
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vloWs ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhiWs ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cnWs ⋆
          array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scrBs0
         else emp) ⋆ Rtail') m9) :
    wp Γ Q X (dsSinglePostFinSub workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p
      doScr scrBuf okF) m9 := by
  unfold dsSinglePostFinSub
  have hpM := hMeta.2.2.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  let coff : BitVec 64 := 400#64 + 2#64 * ps1.n * 8#64
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJepilogue : ∀ (outE : BwenDsOutStruct) (scrF : List (BitVec 8)) (mE : Mem 64),
          scrF.length = scrBs0.length →
          outE.D_lo = out5.D_lo → outE.P_hi = out5.P_hi →
          outE.gap_hi = out5.gap_hi → outE.errCode = out5.errCode →
          (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
            array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
            array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
              ps1.p] ⋆
            BwenDsOutMem (workPtr + 168#64) outE ⋆
            array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
            array64 (workPtr + 400#64) w2n' ⋆
            (if doScr then
              array64 (workPtr + coff) vloWs ⋆
              array64 (workPtr + coff + ps1.p * 8#64) vhiWs ⋆
              array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnWs ⋆
              array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrF
             else emp) ⋆ Rtail') mE →
          J () mE := by
        intro outE scrF mE hscF hD hP hG hEr hmE
        apply hJ () mE
        let ReNoHdr : Mem 64 → Prop :=
          ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
          array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
          array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
          array64 (workPtr + 400#64) w2n' ⋆
          (if doScr then
            array64 (workPtr + coff) vloWs ⋆
            array64 (workPtr + coff + ps1.p * 8#64) vhiWs ⋆
            array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnWs ⋆
            array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrF
           else emp) ⋆ Rtail'
        have hmEE : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          ps1.n, ps1.p] ⋆
            BwenDsOutMem (workPtr + 168#64) outE ⋆ ReNoHdr) mE :=
          sep_cast hmE (by dsimp only [ReNoHdr]; ac_rfl)
        fsplit_wp (ds_single_epilogue_wp hmEE ?_)
        intro mEf hmEf
        cases okF
        · obtain ⟨wb', hl', _, hm''⟩ := hRejoin
            [0#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount, ps1.n,
              ps1.p]
            outE s4Ws a2Ws vloWs vhiWs cnWs w2n' scrF mEf rfl hs4L ha2L hCacheLs hw2n' hscF
            (sep_cast hmEf (by dsimp only [ReNoHdr, coff, Bool.false_eq_true, ↓reduceIte]; ac_rfl))
          exact hRet0 wb' mEf hl' hm''
        · let hdrOk : List (BitVec 64) :=
            [1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount, ps1.n,
              ps1.p]
          obtain ⟨wb', hl', htk64, hm''⟩ := hRejoin hdrOk
            outE s4Ws a2Ws vloWs vhiWs cnWs w2n' scrF mEf rfl hs4L ha2L hCacheLs hw2n' hscF
            (sep_cast hmEf (by dsimp only [ReNoHdr, hdrOk, coff, ↓reduceIte]; ac_rfl))
          exact hQ 1#64 wb' mEf hl' (Or.inr rfl) hm'' fun _ =>
            hOkWitness rfl outE wb' htk64 hD hP hG hEr
      clear hJ
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hdsT : doScr = true := by assumption
            have hsbEq := hscrBufEq hdsT
            obtain ⟨hpVlo5, hpVhi5, hpCn5⟩ := hpCache5 hdsT
            obtain ⟨hvloL, hvhiL, hcnL⟩ := hCacheLs hdsT
            rw [hsbEq]
            refine wp_loop_inv (ts := [i64])
              (fun (j, ()) mJ => j.toNat ≤ ps1.p.toNat ∧
                ∃ scrJ : List (BitVec 8), scrJ.length = scrBs0.length ∧
                  (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                    array64 (certPtr + 16#64) betaWs ⋆
                      array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                      ps1.n, ps1.p] ⋆
                    BwenDsOutMem (workPtr + 168#64) out5 ⋆
                    array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                    array64 (workPtr + 400#64) w2n' ⋆
                    array64 (workPtr + coff) vloWs ⋆
                    array64 (workPtr + coff + ps1.p * 8#64) vhiWs ⋆
                    array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnWs ⋆
                    array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrJ ⋆ Rtail') mJ)
              (fun (j, ()) _ => ps1.p.toNat - j.toNat)
              (fun Jz hJz => by
                sym => fsteps_nogrp; tactic =>
                  exact ⟨Nat.zero_le _, scrBs0, rfl, by
                    simp only [hdsT, ↓reduceIte] at hm9Flat
                    exact sep_cast hm9Flat (by dsimp only [coff]; ac_rfl)⟩)
              (fun Jz (j, ()) mJ hinvZ ihZ => ?_)
            rcases hinvZ with ⟨hjLe, scrJ, hscrJL, hmJ⟩
            clear hm9Flat
            sym =>
              fsteps_nogrp
              · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
              · tactic =>
                  have hj1 := bv64_add1_toNat j (by omega)
                  exact ⟨by rw [hj1]; omega, scrJ.set j.toNat 0#8, by simp [hscrJL], by
                    dsimp only [coff] at hmJ ⊢; framecalc⟩
              · ftactic =>
                  have hJ5 : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                      array64 (certPtr + 16#64) betaWs ⋆
                        array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                        0#64, ps1.n, ps1.p] ⋆
                      BwenDsOutMem (workPtr + 168#64) out5 ⋆
                      array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                      array64 (workPtr + 400#64) w2n' ⋆
                      array64 (workPtr + coff) vloWs ⋆
                      array64 (workPtr + coff + ps1.p * 8#64) vhiWs ⋆
                      array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnWs ⋆
                      array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrJ ⋆
                        Rtail') mJ := fun () => hmJ
                  unfold BwenDsOutMem BwenDsOutStruct.toWords at hmJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      clear hmJ
                      have hmJ := hJ5 ()
                      have hscP : ps1.p.toNat ≤ scrJ.length := by rw [hscrJL]; exact hscrGeP hdsT
                      have h1b : (i8 : Ty).bytes = 1 := rfl
                      have hScrSp : array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrJ =
                          (array (t := i8) (workPtr + coff +
                            3#64 * ps1.p * 8#64) (scrJ.take ps1.p.toNat) ⋆
                           array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64 +
                             BitVec.ofNat 64 ps1.p.toNat) (scrJ.drop ps1.p.toNat)) := by
                        conv => lhs; rw [← List.take_append_drop ps1.p.toNat scrJ]
                        rw [array_append (t := i8), List.length_take_of_le hscP, h1b, Nat.one_mul]
                      rw [hScrSp] at hmJ
                      let RscrC : Mem 64 → Prop :=
                        array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) betaWs ⋆
                        array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                          0#64, ps1.n, ps1.p] ⋆
                        array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                        array64 (workPtr + 400#64) w2n' ⋆
                        array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64 +
                          BitVec.ofNat 64 ps1.p.toNat) (scrJ.drop ps1.p.toNat) ⋆
                        Rtail'
                      refine head_wp_call
                        (vs := (workPtr + 64#64, out5.pCacheVlo, out5.pCacheVhi, out5.pCacheCn,
                          workPtr + coff + 3#64 * ps1.p * 8#64, workPtr + 168#64, ())) rfl
                        (hScreen (workPtr + 64#64, out5.pCacheVlo, out5.pCacheVhi, out5.pCacheCn,
                            workPtr + coff + 3#64 * ps1.p * 8#64, workPtr + 168#64, ()) mJ _ X
                          ⟨ps1, pbuf, vloWs, vhiWs, cnWs, scrJ.take ps1.p.toNat, out5, RscrC,
                           (by
                             rw [hpVlo5, hpVhi5, hpCn5]
                             exact sep_cast hmJ (by dsimp only [RscrC, coff]; ac_rfl)),
                           hMeta, hvloL, hvhiL, hcnL, by simp [hscP],
                           fun _ scrP' out6 m10 hscrP' hD6 hP6 hG6 _ _ hE6 _ hm10 => ?_⟩)
                      clear hmJ
                      sym =>
                        fsteps_nogrp; tactic =>
                          let scrF := scrP' ++ scrJ.drop ps1.p.toNat
                          refine hJepilogue out6 scrF m10
                            (by simp [scrF, hscrP', hscrJL]; omega) hD6 hP6 hG6 hE6 ?_
                          simp only [hdsT, ↓reduceIte]
                          rw [hpVlo5, hpVhi5, hpCn5] at hm10
                          dsimp only [RscrC] at hm10
                          rw [array_append (t := i8) _ scrP' (scrJ.drop ps1.p.toNat), hscrP',
                            show i8.bytes * ps1.p.toNat = ps1.p.toNat from Nat.one_mul _]
                          exact sep_cast hm10 (by dsimp only [coff]; ac_rfl)
        all_goals tactic =>
          exact hJepilogue out5 scrBs0 m9 rfl rfl rfl rfl rfl hm9Flat

private theorem ds_single_after_dual_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr tolBits flags scrBuf omegaHi regHi : BitVec 64}
    {doScr : Bool} {pb cb wb : List UInt8}
    {pws cws certHdr betaWs thetaWs s4Ws a2Ws vloWs vhiWs cnWs w2nWs : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out2 : BwenDsOutStruct}
    {R Rtail' : Mem 64 → Prop} {m6 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLay : ParsedProbLayout probPtr pws ps1 pbuf) (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = cws.getD 0 0#64) (hflEq : flags = cws.getD 1 0#64)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hflags13 : flags = 1#64 ∨ flags = 3#64)
    (hcwsEq : cws.length = 2 + ps1.p.toNat + ps1.n.toNat)
    (hbetaEq : betaWs = (cws.drop 2).take ps1.p.toNat)
    (hbetaL : betaWs.length = ps1.p.toNat) (hthetaL : thetaWs.length = ps1.n.toNat)
    (hw2nL : w2nWs.length = 2 * ps1.n.toNat)
    (hs4L : s4Ws.length = 4) (ha2L : a2Ws.length = 4)
    (hCacheLs : doScr = true → vloWs.length = ps1.p.toNat ∧ vhiWs.length = ps1.p.toNat ∧
      cnWs.length = ps1.p.toNat)
    (hscrGeP : doScr = true → ps1.p.toNat ≤ scrBs0.length)
    (hscrBufEq : doScr = true →
      scrBuf = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64)
    (hpCache : doScr = true →
      out2.pCacheVlo = workPtr + (400#64 + 2#64 * ps1.n * 8#64) ∧
      out2.pCacheVhi = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64 ∧
      out2.pCacheCn = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64)
    (hAllCols : ∀ j : Nat, j < ps1.p.toNat →
      ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
      ColBoxFeas pbuf j (betaWs.getD j 0#64))
    (hDualBlk : ∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
      (ps1.nGroups = 0#64 ∧ BwenSliceCertified P betaWs thetaWs 0 ps1.p.toNat omegaHi regHi) ∨
      GroupSliceCertified P betaWs thetaWs 0 (psEffNg ps1) omegaHi regHi)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' vlo' vhi' cn' w2n' : List (BitVec 64)) (scr' : List (BitVec 8)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 →
        (doScr = true → vlo'.length = ps1.p.toNat ∧ vhi'.length = ps1.p.toNat ∧
          cn'.length = ps1.p.toNat) →
        w2n'.length = 2 * ps1.n.toNat → scr'.length = scrBs0.length →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
          array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) w2n' ⋆
          (if doScr then
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vlo' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhi' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cn' ⋆
            array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scr'
           else emp) ⋆ Rtail') m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hm6 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
        array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) out2 ⋆
        array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
        array64 (workPtr + 400#64) w2nWs ⋆
        (if doScr then
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vloWs ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhiWs ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cnWs ⋆
          array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scrBs0
         else emp) ⋆ Rtail') m6) :
    wp Γ Q X (dsSingleAfterDualSub workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p tolBits
      doScr (workPtr + 400#64) scrBuf (certPtr + 16#64) (certPtr + 16#64 +
        ps1.p * 8#64) omegaHi regHi) m6 := by
  unfold dsSingleAfterDualSub
  obtain ⟨P0, hValP⟩ := validatedProb_of_meta_and_cols hMeta
    (fun j hj => ⟨(hAllCols j hj).1, (hAllCols j hj).2.1⟩)
  obtain ⟨P, hn', hp', hng', hDecP, hX', hy', hC', hgp', hgk'⟩ :=
    decodeProbWords_of_parsed_validated hLay hValP
  obtain ⟨Rct, hRct, hm6C⟩ :
      ∃ Rct : Mem 64 → Prop,
        Rct = ((if doScr then
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vloWs ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhiWs ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cnWs ⋆
          array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scrBs0
         else emp) ⋆ Rtail') ∧
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
          array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p] ⋆
          BwenDsOutMem (workPtr + 168#64) out2 ⋆
          array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
          array64 (workPtr + 400#64) w2nWs ⋆ Rct) m6 :=
    ⟨_, rfl, sep_cast hm6 (by ac_rfl)⟩
  clear hm6
  let Rdf : Mem 64 → Prop :=
    array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) betaWs ⋆
    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆
    array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
    array64 (workPtr + 400#64) w2nWs ⋆ Rct
  refine head_wp_call
    (vs := (workPtr + 64#64, certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
    (hDualFit (workPtr + 64#64, certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ()) m6 _ X
      ⟨ps1, pbuf, thetaWs, out2, Rdf, sep_cast hm6C (by dsimp only [Rdf]; ac_rfl),
       hMeta, hthetaL, fun dualFitLo out3 m7 hme3 hm7 hDualFitOk => ?_⟩)
  clear hm6C
  have hm7Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
      array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
        ps1.p] ⋆
      array64 (workPtr + 168#64) out3.toWords ⋆
      array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
      array64 (workPtr + 400#64) w2nWs ⋆ Rct) m7 := by
    unfold BwenDsOutMem at hm7; exact sep_cast hm7 (by dsimp only [Rdf]; ac_rfl)
  unfold BwenDsOutStruct.toWords at hm7Flat
  clear hm7
  sym =>
    fsteps_nogrp
    · fcall hSubLo; rename_i dLo hdLo
      fsteps_nogrp
      · ftactic =>
          have hdfF : f64IsFinite dualFitLo = true :=
            (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hdLoF : f64IsFinite dLo = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
          obtain ⟨_, hDualBd⟩ := hDualFitOk hdfF
          obtain ⟨_, _, hdLoSub⟩ := hdLo hdLoF
          let Rpf : Mem 64 → Prop :=
            array64 certPtr certHdr ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
            array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
              ps1.p] ⋆
            array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆ Rct
          refine head_wp_call
            (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 400#64, workPtr + 168#64, ())) rfl
            (hPrimalFit (workPtr + 64#64, certPtr + 16#64, workPtr + 400#64, workPtr + 168#64,
              ()) m7 _ X
              ⟨ps1, pbuf, betaWs, w2nWs, out3, Rpf,
               (by
                 unfold BwenDsOutMem BwenDsOutStruct.toWords
                 exact sep_cast hm7Flat (by dsimp only [Rpf]; ac_rfl)),
               hMeta, hbetaL, hw2nL, fun fitHi w2n' out4 m8 hw2n' hme4 hm8 hPFitOk => ?_⟩)
          clear hm7Flat
          have hm8Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
              array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
                ps1.p] ⋆
              array64 (workPtr + 168#64) out4.toWords ⋆
              array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
              array64 (workPtr + 400#64) w2n' ⋆ Rct) m8 := by
            unfold BwenDsOutMem at hm8; exact sep_cast hm8 (by dsimp only [Rpf]; ac_rfl)
          unfold BwenDsOutStruct.toWords at hm8Flat
          clear hm8
          sym =>
            fsteps_nogrp
            · fcall hAddHi; rename_i pHi hpHi
              fsteps_nogrp
              · ftactic =>
                  have hfitF : f64IsFinite fitHi = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hpHiF : f64IsFinite pHi = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  obtain ⟨_, hPrimalBd⟩ := hPFitOk hfitF
                  obtain ⟨_, _, hpHiAdd⟩ := hpHi hpHiF
                  let Rfin : Mem 64 → Prop :=
                    ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                    array64 (certPtr + 16#64) betaWs ⋆
                      array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                      ps1.n, ps1.p] ⋆
                    array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                    array64 (workPtr + 400#64) w2n' ⋆ Rct
                  refine head_wp_call
                    (vs := (pHi, dLo, tolBits, workPtr + 168#64, ())) rfl
                    (hFinalize (pHi, dLo, tolBits, workPtr + 168#64, ()) m8 _ X
                      ⟨out4, Rfin, by
                        unfold BwenDsOutMem BwenDsOutStruct.toWords
                        exact sep_cast hm8Flat (by dsimp only [Rfin]; ac_rfl),
                       fun okF out5 m9 hme5 hm9 hFinOk => ?_⟩)
                  clear hm8Flat
                  have hm9Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                      array64 (certPtr + 16#64) betaWs ⋆
                        array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                        0#64, ps1.n, ps1.p] ⋆
                      BwenDsOutMem (workPtr + 168#64) out5 ⋆
                      array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                      array64 (workPtr + 400#64) w2n' ⋆
                      (if doScr then
                        array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vloWs ⋆
                        array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhiWs ⋆
                        array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) +
                          2#64 * ps1.p * 8#64) cnWs ⋆
                        array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) +
                          3#64 * ps1.p * 8#64) scrBs0
                       else emp) ⋆ Rtail') m9 := by
                    dsimp only [Rfin] at hm9; rw [hRct] at hm9; exact sep_cast hm9 (by ac_rfl)
                  clear hm9
                  have hme52 := dsOutMetaEq_trans hme5 (dsOutMetaEq_trans hme4 hme3)
                  have hOkWitness : okF = true → ∀ (outE : BwenDsOutStruct) (wb' : List UInt8),
                      wb'.take 64 =
                        bytes64 [1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode,
                          outE.screenedCount, ps1.n, ps1.p] →
                      outE.D_lo = out5.D_lo → outE.P_hi = out5.P_hi →
                      outE.gap_hi = out5.gap_hi → outE.errCode = out5.errCode →
                      BwenDsSingleWitness pb cb wb' := fun hokT outE wb' htk64 hD hP hG hEr => by
                    obtain ⟨hPeq, hDeq, _, hErrOk, hgapF, hgapNN, _, _, hsubGap, hleTol⟩ :=
                      hFinOk hokT
                    let hdrOk : List (BitVec 64) :=
                      [1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount,
                        ps1.n, ps1.p]
                    refine ⟨pws, cws, hdrOk, P,
                      ⟨1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount,
                        ps1.n, ps1.p⟩,
                      hpwsB, hDecP, hcwsB, by rw [hcwsEq, hn', hp', hValP.1, hValP.2.1],
                      hflEq ▸ hflags13, htk64.symm, rfl, rfl, hEr.trans hErrOk,
                      by rw [hn']; exact hValP.1, by rw [hp']; exact hValP.2.1, ?_⟩
                    rw [hD, hP, hG, hDeq, hPeq, hp', ← hValP.2.1, ← hbetaEq, ← htolEq]
                    have hUc0 := unifiedCertWitness_of_single hValP hbetaL htolF htolNN hdLoF hpHiF
                      hgapF hgapNN (hleTol htolF) hsubGap hdLoSub hpHiAdd
                      (hDualBd P0 hValP) (hPrimalBd P0 hValP)
                      (fun j hj => (hAllCols j hj).2.2) (hDualBlk P0 hValP)
                    exact unifiedCertWitness_congr hn' hp' hng' hX' hy' hC' hgp' hgk' hUc0
                  fsplit_wp
                    (ds_single_post_fin_wp hScreen hMeta hw2n' hs4L ha2L hCacheLs hscrGeP hscrBufEq
                    (fun h => ⟨hme52.2.2.2.2.2.1.trans (hpCache h).1,
                               hme52.2.2.2.2.2.2.1.trans (hpCache h).2.1,
                               hme52.2.2.2.2.2.2.2.1.trans (hpCache h).2.2⟩)
                    hOkWitness hRet0 hRejoin hQ hm9Flat)
              · ftactic =>
                  obtain ⟨Re4, hRe4, hmE4⟩ :
                      ∃ Re4 : Mem 64 → Prop,
                        Re4 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                          array64 (certPtr + 16#64) betaWs ⋆
                            array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                          array64 (workPtr + 168#64) out4.toWords ⋆
                          array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                          array64 (workPtr + 400#64) w2n' ⋆ Rct) ∧
                        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                          0#64, ps1.n, ps1.p] ⋆ Re4) m8 :=
                    ⟨_, rfl, sep_cast hm8Flat (by unfold BwenDsOutStruct.toWords; ac_rfl)⟩
                  clear hm8Flat
                  have hLift : ∀ m' : Mem 64,
                      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
                        bwenErrPrimalNonfin, 0#64, ps1.n, ps1.p] ⋆ Re4) m' →
                      Q (0#64, ()) m' := fun m' hm' => by
                    rw [hRe4, hRct] at hm'
                    obtain ⟨wb', hl', _, hm''⟩ := hRejoin
                      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrPrimalNonfin, 0#64, ps1.n,
                        ps1.p]
                      out4 s4Ws a2Ws vloWs vhiWs cnWs w2n' scrBs0 m' rfl hs4L ha2L hCacheLs hw2n'
                        rfl
                      (by unfold BwenDsOutMem; exact sep_cast hm' (by ac_rfl))
                    exact hRet0 wb' m' hl' hm''
                  sym => fsteps; tactic =>
                    refine hLift _ ?_
                    dsimp only [ivNInfBits, ivPInfBits, bwenErrPrimalNonfin, bwenErrBadBuf] at *
                    framecalc
            · ftactic =>
                obtain ⟨Re4, hRe4, hmE4⟩ :
                    ∃ Re4 : Mem 64 → Prop,
                      Re4 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                        array64 (certPtr + 16#64) betaWs ⋆
                          array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                        array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                        array64 (workPtr + 400#64) w2n' ⋆ Rct) ∧
                      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                        0#64, ps1.n, ps1.p] ⋆
                       array64 (workPtr + 168#64) out4.toWords ⋆ Re4) m8 :=
                  ⟨_, rfl, sep_cast hm8Flat (by unfold BwenDsOutStruct.toWords; ac_rfl)⟩
                unfold BwenDsOutStruct.toWords at hmE4; clear hm8Flat
                have hLift : ∀ m' : Mem 64,
                    (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out4.errCode, 0#64,
                      ps1.n, ps1.p] ⋆
                     array64 (workPtr + 168#64) out4.toWords ⋆ Re4) m' →
                    Q (0#64, ()) m' := fun m' hm' => by
                  rw [hRe4, hRct] at hm'
                  obtain ⟨wb', hl', _, hm''⟩ := hRejoin
                    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out4.errCode, 0#64, ps1.n, ps1.p]
                    out4 s4Ws a2Ws vloWs vhiWs cnWs w2n' scrBs0 m' rfl hs4L ha2L hCacheLs hw2n' rfl
                    (by unfold BwenDsOutMem; exact sep_cast hm' (by ac_rfl))
                  exact hRet0 wb' m' hl' hm''
                sym => fsteps; tactic =>
                  refine hLift _ ?_
                  dsimp only [BwenDsOutStruct.toWords, ivNInfBits, ivPInfBits, bwenErrBadBuf] at *
                  framecalc
      · ftactic =>
          obtain ⟨Re3, hRe3, hmE3⟩ :
              ∃ Re3 : Mem 64 → Prop,
                Re3 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                  array64 (certPtr + 16#64) betaWs ⋆
                    array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                  array64 (workPtr + 168#64) out3.toWords ⋆
                  array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                  array64 (workPtr + 400#64) w2nWs ⋆ Rct) ∧
                (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                  ps1.n, ps1.p] ⋆ Re3) m7 :=
            ⟨_, rfl, sep_cast hm7Flat (by unfold BwenDsOutStruct.toWords; ac_rfl)⟩
          clear hm7Flat
          have hLift : ∀ m' : Mem 64,
              (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrDualNonfin, 0#64,
                ps1.n, ps1.p] ⋆ Re3) m' →
              Q (0#64, ()) m' := fun m' hm' => by
            rw [hRe3, hRct] at hm'
            obtain ⟨wb', hl', _, hm''⟩ := hRejoin
              [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrDualNonfin, 0#64, ps1.n, ps1.p]
              out3 s4Ws a2Ws vloWs vhiWs cnWs w2nWs scrBs0 m' rfl hs4L ha2L hCacheLs hw2nL rfl
              (by unfold BwenDsOutMem; exact sep_cast hm' (by ac_rfl))
            exact hRet0 wb' m' hl' hm''
          sym => fsteps; tactic =>
            refine hLift _ ?_
            dsimp only [ivNInfBits, ivPInfBits, bwenErrDualNonfin, bwenErrBadBuf] at *; framecalc
    · ftactic =>
        obtain ⟨Re3, hRe3, hmE3⟩ :
            ∃ Re3 : Mem 64 → Prop,
              Re3 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                array64 (certPtr + 16#64) betaWs ⋆
                  array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                array64 (workPtr + 400#64) w2nWs ⋆ Rct) ∧
              (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                ps1.n, ps1.p] ⋆
               array64 (workPtr + 168#64) out3.toWords ⋆ Re3) m7 :=
          ⟨_, rfl, sep_cast hm7Flat (by unfold BwenDsOutStruct.toWords; ac_rfl)⟩
        unfold BwenDsOutStruct.toWords at hmE3; clear hm7Flat
        have hLift : ∀ m' : Mem 64,
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out3.errCode, 0#64, ps1.n,
              ps1.p] ⋆
             array64 (workPtr + 168#64) out3.toWords ⋆ Re3) m' →
            Q (0#64, ()) m' := fun m' hm' => by
          rw [hRe3, hRct] at hm'
          obtain ⟨wb', hl', _, hm''⟩ := hRejoin
            [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out3.errCode, 0#64, ps1.n, ps1.p]
            out3 s4Ws a2Ws vloWs vhiWs cnWs w2nWs scrBs0 m' rfl hs4L ha2L hCacheLs hw2nL rfl
            (by unfold BwenDsOutMem; exact sep_cast hm' (by ac_rfl))
          exact hRet0 wb' m' hl' hm''
        sym => fsteps; tactic =>
          refine hLift _ ?_
          dsimp only [BwenDsOutStruct.toWords, ivNInfBits, ivPInfBits, bwenErrBadBuf] at *
          framecalc

private theorem ds_single_grp_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr : BitVec 64} {doScr : Bool} {pb cb wb : List UInt8}
    {certHdr betaWs thetaWs s4_0 a2_0 cacheVlo0 cacheVhi0 cacheCn0 w2nWs : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out1 : BwenDsOutStruct}
    {R Rtail' : Mem 64 → Prop} {J : Cont [f64, f64]} {m5 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hCtx : DualCtxSound ps1.n.toNat thetaWs out1)
    (hbetaL : betaWs.length = ps1.p.toNat) (hw2nL : w2nWs.length = 2 * ps1.n.toNat)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4)
    (hCacheLs0 : doScr = true → cacheVlo0.length = ps1.p.toNat ∧ cacheVhi0.length = ps1.p.toNat ∧
      cacheCn0.length = ps1.p.toNat)
    (hpS4_1 : out1.pS4 = workPtr + 336#64) (hpA2_1 : out1.pA2_4 = workPtr + 368#64)
    (hpScr_1 : out1.pScreenOut = 0#64)
    (hpCache1 : (doScr = true →
      out1.pCacheVlo = workPtr + (400#64 + 2#64 * ps1.n * 8#64) ∧
      out1.pCacheVhi = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64 ∧
      out1.pCacheCn = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) ∧
      (doScr = false → out1.pCacheVlo = 0#64))
    (hngNe : ps1.nGroups ≠ 0#64)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin' : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' vlo' vhi' cn' w2n' : List (BitVec 64)) (scr' : List (BitVec 8)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 →
        (doScr = true → vlo'.length = ps1.p.toNat ∧ vhi'.length = ps1.p.toNat ∧
          cn'.length = ps1.p.toNat) →
        w2n'.length = 2 * ps1.n.toNat → scr'.length = scrBs0.length →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
          array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) w2n' ⋆
          (if doScr then
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vlo' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhi' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cn' ⋆
            array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scr'
           else emp) ⋆ Rtail') m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m')
    (hJafterDual : ∀ (omegaHi regHi : BitVec 64) (out2 : BwenDsOutStruct)
        (s4' a2' vlo' vhi' cn' : List (BitVec 64)) (m6 : Mem 64),
        DsOutMetaEq out2 out1 → s4'.length = 4 → a2'.length = 4 →
        (doScr = true → vlo'.length = ps1.p.toNat ∧ vhi'.length = ps1.p.toNat ∧
          cn'.length = ps1.p.toNat) →
        (∀ j : Nat, j < ps1.p.toNat →
          ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
          ColBoxFeas pbuf j (betaWs.getD j 0#64)) →
        (∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
          (ps1.nGroups = 0#64 ∧ BwenSliceCertified P betaWs thetaWs 0 ps1.p.toNat omegaHi regHi) ∨
          GroupSliceCertified P betaWs thetaWs 0 (psEffNg ps1) omegaHi regHi) →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
          array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p] ⋆
          BwenDsOutMem (workPtr + 168#64) out2 ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) w2nWs ⋆
          (if doScr then
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vlo' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhi' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cn' ⋆
            array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scrBs0
           else emp) ⋆ Rtail') m6 →
        J (omegaHi, regHi, ()) m6)
    (hm5Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
        array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) out1 ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) w2nWs ⋆
        (if doScr then
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) cacheVlo0 ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) cacheVhi0 ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
          array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scrBs0
         else emp) ⋆ Rtail') m5) :
    wp Γ Q X (dsSingleGrpLoopSub workPtr (workPtr + 64#64) (workPtr + 168#64)
      (certPtr + 16#64) (certPtr + 16#64 + ps1.p * 8#64) (J, ()) ps1.nGroups) m5 := by
  unfold dsSingleGrpLoopSub
  have hpM := hMeta.2.2.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  let coff : BitVec 64 := 400#64 + 2#64 * ps1.n * 8#64
  have hpCache1' : (doScr = true →
      out1.pCacheVlo = workPtr + coff ∧ out1.pCacheVhi = workPtr + coff + ps1.p * 8#64 ∧
      out1.pCacheCn = workPtr + coff + 2#64 * ps1.p * 8#64) ∧
      (doScr = false → out1.pCacheVlo = 0#64) := hpCache1
  let useCache : Bool := doScr && (workPtr + coff != 0#64)
  have hUseCacheP : (out1.pCacheVlo = 0#64) ↔ (useCache = false) := by
    cases hdo : doScr
    · simp [useCache, hdo, hpCache1'.2 hdo]
    · have h1 := (hpCache1'.1 hdo).1; simp [useCache, hdo, h1]
  let auxExtra (vlo vhi cn : List (BitVec 64)) : Mem 64 → Prop :=
    if doScr then
      (if workPtr + coff = 0#64 then
        array64 (workPtr + coff) vlo ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhi ⋆
        array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn else emp) ⋆
      array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0
    else emp
  have hPackAux : ∀ (out' : BwenDsOutStruct) (s4' a2' vlo' vhi' cn' : List (BitVec 64)),
      DsOutMetaEq out' out1 →
      (array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
       (if doScr then
         array64 (workPtr + coff) vlo' ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhi' ⋆
         array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn' ⋆
         array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp)) =
      (DsAuxMem out' ⟨s4', a2', if useCache then vlo' else [], if useCache then vhi' else [],
         if useCache then cn' else [], []⟩ ⋆
           auxExtra vlo' vhi' cn') := fun out' s4' a2' vlo' vhi' cn' hme' => by
    rw [dsAuxMem_eq_of_meta _ hme']; unfold DsAuxMem auxExtra
    rw [hpS4_1, hpA2_1, hpScr_1]
    cases hdo : doScr
    · simp [hpCache1'.2 hdo, sep_emp]
    · obtain ⟨h1, h2, h3⟩ := hpCache1'.1 hdo
      by_cases h0 : workPtr + coff = 0#64
      · simp [h0, h1, sep_emp]
      · simp [useCache, hdo, h0, h1, h2, h3, sep_emp]; ac_rfl
  have hngN : ps1.nGroups.toNat = psEffNg ps1 := by
    have hne : ps1.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h)
    unfold psEffNg; simp [beq_false_of_ne hne]
  refine wp_loop_inv (ts := [f64, f64, i64])
    (fun (omG, rgG, g, ()) mG =>
      g.toNat ≤ ps1.nGroups.toNat ∧
      f64IsFinite omG = true ∧ f64IsFinite rgG = true ∧
      (∀ gc : Nat, gc < g.toNat →
        ∀ j : Nat, psGrpStart ps1 pbuf gc ≤ j → j < psGrpEnd ps1 pbuf gc →
          ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
          ColBoxFeas pbuf j (betaWs.getD j 0#64)) ∧
      (∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
        GroupSliceCertified P betaWs thetaWs 0 g.toNat omG rgG) ∧
      ∃ (outG : BwenDsOutStruct) (s4G a2G vloG vhiG cnG : List (BitVec 64)),
        DsOutMetaEq outG out1 ∧ s4G.length = 4 ∧ a2G.length = 4 ∧
        (doScr = true → vloG.length = ps1.p.toNat ∧ vhiG.length = ps1.p.toNat ∧
          cnG.length = ps1.p.toNat) ∧
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
          array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p] ⋆
          BwenDsOutMem (workPtr + 168#64) outG ⋆
          array64 (workPtr + 336#64) s4G ⋆ array64 (workPtr + 368#64) a2G ⋆
          array64 (workPtr + 400#64) w2nWs ⋆
          (if doScr then
            array64 (workPtr + coff) vloG ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhiG ⋆
            array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnG ⋆
            array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆ Rtail') mG)
    (fun (_, _, g, ()) _ => ps1.nGroups.toNat - g.toNat)
    (fun Jg hJg => by
      sym => fsteps_nogrp; tactic =>
        have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        exact ⟨by rw [h0]; exact Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero,
          fun _ h => by rw [h0] at h; omega,
          fun P _ => ⟨f64IsFinite_zero, f64IsFinite_zero,
            ⟨fun _ => 0, fun _ h1 h2 => by rw [h0] at h2; omega, by
              rw [h0, rangeSum_empty, hz0]; decide⟩,
            ⟨fun _ => 0, fun _ h1 h2 => by rw [h0] at h2; omega, by
              rw [h0, rangeSum_empty, hz0]; decide⟩⟩,
          out1, s4_0, a2_0, cacheVlo0, cacheVhi0, cacheCn0,
          dsOutMetaEq_refl out1, hs4L0, ha2L0, hCacheLs0, hm5Flat⟩)
    (fun Jg (omG, rgG, g, ()) mG hinvG ihG => ?_)
  rcases hinvG with ⟨hgLe, homF, hrgF, hColsG, hGrpCert,
    outG, s4G, a2G, vloG, vhiG, cnG, hmeG1, hs4G, ha2G, hCG, hmG⟩
  clear hm5Flat
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgLt : g.toNat < ps1.nGroups.toNat := by assumption
        have hCtxG : DualCtxSound ps1.n.toNat thetaWs outG := by
          have := hCtx; unfold DualCtxSound at this ⊢
          rwa [← hmeG1.1, ← hmeG1.2.1, ← hmeG1.2.2.1] at this
        have hmGAux : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 (certPtr + 16#64) betaWs ⋆
            array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
              BwenDsOutMem (workPtr + 168#64) outG ⋆
            DsAuxMem outG ⟨s4G, a2G, if useCache then vloG else [], if useCache then vhiG else [],
              if useCache then cnG else [], []⟩ ⋆
            (array64 certPtr certHdr ⋆
             array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
               ps1.p] ⋆
             array64 (workPtr + 400#64) w2nWs ⋆ auxExtra vloG vhiG cnG ⋆ Rtail')) mG := by
          have hp := hPackAux outG s4G a2G vloG vhiG cnG hmeG1
          have h1 : ((array64 (workPtr + 336#64) s4G ⋆ array64 (workPtr + 368#64) a2G ⋆
              (if doScr then
                array64 (workPtr + coff) vloG ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhiG ⋆
                array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnG ⋆
                array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp)) ⋆
              (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
               array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
               array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                 ps1.n, ps1.p] ⋆
               BwenDsOutMem (workPtr + 168#64) outG ⋆ array64 (workPtr + 400#64) w2nWs ⋆
                 Rtail')) mG :=
            sep_cast hmG (by ac_rfl)
          rw [hp] at h1; exact sep_cast h1 (by ac_rfl)
        clear hmG
        refine head_wp_call
          (vs := (workPtr + 64#64, g, certPtr + 16#64,
            certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
          (hGrpEval (workPtr + 64#64, g, certPtr + 16#64, certPtr + 16#64 + ps1.p * 8#64, workPtr +
            168#64, ()) mG _ X
            ⟨ps1, pbuf, betaWs, thetaWs, outG, _, _, hmGAux, hMeta, hCtxG, hbetaL, by omega,
             hmeG1.2.2.2.2.2.2.2.2.1.trans hpScr_1, hs4G, ha2G,
             fun hne => by
               have huT : useCache = true := by
                 cases hu : useCache
                 · exact absurd (hmeG1.2.2.2.2.2.1.trans (hUseCacheP.mpr hu)) hne
                 · rfl
               have hdsT : doScr = true := by simp [useCache] at huT; exact huT.1
               simp [huT, (hCG hdsT).1, (hCG hdsT).2.1, (hCG hdsT).2.2],
             fun okG outG2 abG2 mG2 hmeG2 hs4G2 ha2G2 hv1G2 hv2G2 hcnG2 _ hmG2 hokG => ?_⟩)
        have hmeG21 := dsOutMetaEq_trans hmeG2 hmeG1
        let vloG2 := if useCache then abG2.vloWs else vloG
        let vhiG2 := if useCache then abG2.vhiWs else vhiG
        let cnG2 := if useCache then abG2.cnWs else cnG
        have hCG2 : doScr = true → vloG2.length = ps1.p.toNat ∧ vhiG2.length = ps1.p.toNat ∧
          cnG2.length = ps1.p.toNat := fun hds => by
          by_cases hu : useCache = true
          · simp [vloG2, vhiG2, cnG2, hu, hv1G2, hv2G2, hcnG2, (hCG hds).1, (hCG hds).2.1,
              (hCG hds).2.2]
          · have huF : useCache = false := Bool.eq_false_iff.mpr hu
            simp [vloG2, vhiG2, cnG2, huF, (hCG hds).1, (hCG hds).2.1, (hCG hds).2.2]
        have hmG2Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
            array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
            array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
              ps1.p] ⋆
            BwenDsOutMem (workPtr + 168#64) outG2 ⋆
            array64 (workPtr + 336#64) abG2.s4Ws ⋆ array64 (workPtr + 368#64) abG2.a2Ws ⋆
            array64 (workPtr + 400#64) w2nWs ⋆
            (if doScr then
              array64 (workPtr + coff) vloG2 ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhiG2 ⋆
              array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnG2 ⋆
              array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆
                Rtail') mG2 := by
          have hEqAux : (DsAuxMem outG2 abG2 ⋆ auxExtra vloG vhiG cnG) =
              (DsAuxMem outG2 ⟨abG2.s4Ws, abG2.a2Ws, if useCache then vloG2 else [],
                if useCache then vhiG2 else [],
                if useCache then cnG2 else [], []⟩ ⋆ auxExtra vloG2 vhiG2 cnG2) := by
            rw [dsAuxMem_eq_of_meta _ hmeG21, dsAuxMem_eq_of_meta _ hmeG21]
            unfold DsAuxMem auxExtra; rw [hpS4_1, hpA2_1, hpScr_1]
            cases hdo : doScr
            · simp [hpCache1'.2 hdo, sep_emp]
            · obtain ⟨h1, _, _⟩ := hpCache1'.1 hdo
              by_cases h0 : workPtr + coff = 0#64
              · simp [useCache, h0, h1, vloG2, vhiG2, cnG2, sep_emp]
              · simp [useCache, hdo, h0, h1, vloG2, vhiG2, cnG2, sep_emp]
          have h1 : ((DsAuxMem outG2 abG2 ⋆ auxExtra vloG vhiG cnG) ⋆
              (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
               array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
               array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                 ps1.n, ps1.p] ⋆
               BwenDsOutMem (workPtr + 168#64) outG2 ⋆ array64 (workPtr + 400#64) w2nWs ⋆
                 Rtail')) mG2 :=
            sep_cast hmG2 (by ac_rfl)
          rw [hEqAux, ← hPackAux outG2 abG2.s4Ws abG2.a2Ws vloG2 vhiG2 cnG2 hmeG21] at h1
          exact sep_cast h1 (by ac_rfl)
        clear hmGAux hmG2
        cases okG
        · obtain ⟨Rg1, hRg1, hmG1⟩ :
              ∃ Rg1 : Mem 64 → Prop,
                Rg1 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                  array64 (certPtr + 16#64) betaWs ⋆
                    array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                  array64 (workPtr + 336#64) abG2.s4Ws ⋆ array64 (workPtr + 368#64) abG2.a2Ws ⋆
                  array64 (workPtr + 400#64) w2nWs ⋆
                  (if doScr then
                    array64 (workPtr + coff) vloG2 ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhiG2 ⋆
                    array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnG2 ⋆
                    array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆
                      Rtail') ∧
                (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                  ps1.n, ps1.p] ⋆
                 array64 (workPtr + 168#64) outG2.toWords ⋆ Rg1) mG2 := by
            unfold BwenDsOutMem at hmG2Flat; exact ⟨_, rfl, sep_cast hmG2Flat (by ac_rfl)⟩
          unfold BwenDsOutStruct.toWords at hmG1; clear hmG2Flat
          have hLift : ∀ m' : Mem 64,
              (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, outG2.errCode, 0#64,
                ps1.n, ps1.p] ⋆
               array64 (workPtr + 168#64) outG2.toWords ⋆ Rg1) m' →
              Q (0#64, ()) m' := fun m' hm' => by
            rw [hRg1] at hm'
            obtain ⟨wb', hl', _, hm''⟩ := hRejoin'
              [0#64, ivNInfBits, ivPInfBits, ivPInfBits, outG2.errCode, 0#64, ps1.n, ps1.p]
              outG2 abG2.s4Ws abG2.a2Ws vloG2 vhiG2 cnG2 w2nWs scrBs0 m' rfl hs4G2 ha2G2 hCG2 hw2nL
                rfl
              (by unfold BwenDsOutMem; exact sep_cast hm' (by dsimp only [coff]; ac_rfl))
            exact hRet0 wb' m' hl' hm''
          sym => fsteps; tactic =>
            refine hLift _ ?_
            dsimp only [BwenDsOutStruct.toWords, ivNInfBits, ivPInfBits, bwenErrBadBuf] at *
            framecalc
        obtain ⟨hColsStep, hGrpStep⟩ := hokG rfl
        have hg1 := bv64_add1_toNat g (by omega)
        have hG2Flat : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
            array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
            array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
              ps1.p] ⋆
            BwenDsOutMem (workPtr + 168#64) outG2 ⋆
            array64 (workPtr + 336#64) abG2.s4Ws ⋆ array64 (workPtr + 368#64) abG2.a2Ws ⋆
            array64 (workPtr + 400#64) w2nWs ⋆
            (if doScr then
              array64 (workPtr + coff) vloG2 ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhiG2 ⋆
              array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnG2 ⋆
              array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆
                Rtail') mG2 := fun () => hmG2Flat
        unfold BwenDsOutMem BwenDsOutStruct.toWords at hmG2Flat
        sym =>
          fsteps_nogrp
          fcall hAddHi; rename_i omN hOmN
          fsteps_nogrp
          fcall hAddHi; rename_i rgN hRgN
          ftactic =>
            clear hmG2Flat
            have hmG2Flat := hG2Flat ()
            refine wp_step_grp0 (fun mF => mF = mG2) (fun Jn hJn => ?_) (fun _ mF hmF => ?_)
            rotate_left
            · subst mF
              obtain ⟨Rn1, hRn1, hmN1⟩ :
                  ∃ Rn1 : Mem 64 → Prop,
                    Rn1 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                      array64 (certPtr + 16#64) betaWs ⋆
                        array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                      BwenDsOutMem (workPtr + 168#64) outG2 ⋆
                      array64 (workPtr + 336#64) abG2.s4Ws ⋆ array64 (workPtr + 368#64) abG2.a2Ws ⋆
                      array64 (workPtr + 400#64) w2nWs ⋆
                      (if doScr then
                        array64 (workPtr + coff) vloG2 ⋆
                          array64 (workPtr + coff + ps1.p * 8#64) vhiG2 ⋆
                        array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cnG2 ⋆
                        array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆
                          Rtail') ∧
                    (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                      ps1.n, ps1.p] ⋆ Rn1) mG2 :=
                ⟨_, rfl, sep_cast hmG2Flat (by ac_rfl)⟩
              clear hmG2Flat
              have hLift : ∀ m' : Mem 64,
                  (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrDualNonfin,
                    0#64, ps1.n, ps1.p] ⋆ Rn1) m' →
                  Q (0#64, ()) m' := fun m' hm' => by
                rw [hRn1] at hm'
                obtain ⟨wb', hl', _, hm''⟩ := hRejoin'
                  [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrDualNonfin, 0#64, ps1.n, ps1.p]
                  outG2 abG2.s4Ws abG2.a2Ws vloG2 vhiG2 cnG2 w2nWs scrBs0 m' rfl hs4G2 ha2G2 hCG2
                    hw2nL rfl
                  (sep_cast hm' (by dsimp only [coff]; ac_rfl))
                exact hRet0 wb' m' hl' hm''
              sym => fsteps; tactic =>
                refine hLift _ ?_
                dsimp only [ivNInfBits, ivPInfBits, bwenErrDualNonfin, bwenErrBadBuf] at *
                framecalc
            sym =>
              fsteps_nogrp
              all_goals ftactic => try exact rfl
              · tactic => rw [hg1]; omega
              · tactic =>
                  have homNF : f64IsFinite omN = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hrgNF : f64IsFinite rgN = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  refine ⟨by rw [hg1]; omega, homNF, hrgNF,
                    fun gc hgc j hj1 hj2 => ?_, fun P hVal => ?_,
                    outG2, abG2.s4Ws, abG2.a2Ws, vloG2, vhiG2, cnG2,
                    hmeG21, hs4G2, ha2G2, hCG2, hmG2Flat⟩
                  · rw [hg1] at hgc
                    by_cases hlt : gc < g.toNat
                    · exact hColsG gc hlt j hj1 hj2
                    · obtain rfl : gc = g.toNat := by omega
                      exact hColsStep j hj1 hj2
                  · obtain ⟨_, _, haddC⟩ := hOmN homNF
                    obtain ⟨_, _, haddR⟩ := hRgN hrgNF
                    obtain ⟨_, _, ⟨cP, hcbP, hscP⟩, ⟨sP, hsNB, hsR⟩⟩ := hGrpCert P hVal
                    have hEffEq := psEffNg_eq_of_val hVal
                    have hgP : g.toNat < P.effNg := by omega
                    obtain ⟨_, _, hcbG, sG, hsGnn, hsGsq, hbpG⟩ := hGrpStep P hVal hgP
                    let cN : Fin P.effNg → Rat := fun k =>
                      if k.val = g.toNat then f64ValRat outG2.partial_conj_hi else cP k
                    let sN : Fin P.effNg → Rat := fun k =>
                      if k.val = g.toNat then sG else sP k
                    refine ⟨homNF, hrgNF, ⟨cN, fun k hk1 hk2 => ?_, ?_⟩,
                      ⟨sN, fun k hk1 hk2 => ?_, ?_⟩⟩
                    · rw [hg1] at hk2; dsimp only [cN]
                      by_cases heq : k.val = g.toNat
                      · simp only [heq, ↓reduceIte]
                        have hfin : (⟨g.toNat, hgP⟩ : Fin P.effNg) = k := Fin.ext heq.symm
                        rw [← hfin]; exact hcbG
                      · simp only [heq, ↓reduceIte]; exact hcbP k hk1 (by omega)
                    · rw [hg1]; dsimp only [cN]
                      rw [EntryWorkerReduce.rangeSum_update (p :=
                        P.effNg) (Nat.zero_le _) hgP cP _]; grind
                    · rw [hg1] at hk2; dsimp only [sN]
                      by_cases heq : k.val = g.toNat
                      · simp only [heq, ↓reduceIte]
                        have hfin : (⟨g.toNat, hgP⟩ : Fin P.effNg) = k := Fin.ext heq.symm
                        rw [← hfin]; exact ⟨hsGnn, hsGsq⟩
                      · simp only [heq, ↓reduceIte]; exact hsNB k hk1 (by omega)
                    · rw [hg1, rangeSum_step (p := P.effNg) (Nat.zero_le _) hgP]
                      have hcongr : rangeSum 0 g.toNat
                          (fun k =>
                            P.blockPen k (fun j => f64ValRat (betaWs.getD j.val 0#64)) (sN k)) =
                          rangeSum 0 g.toNat
                          (fun k =>
                            P.blockPen k (fun j => f64ValRat (betaWs.getD j.val 0#64)) (sP k)) :=
                        rangeSum_congr fun k _ hk2 => by dsimp only [sN]; simp [Nat.ne_of_lt hk2]
                      rw [hcongr]; dsimp only [sN]; simp only [↓reduceIte]; grind
    · tactic =>
        have hgEq : g.toNat = ps1.nGroups.toNat := by omega
        have hAllColsG : ∀ j : Nat, j < ps1.p.toNat →
            ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
            ColBoxFeas pbuf j (betaWs.getD j 0#64) := by
          intro j hj
          have hngPos : 0 < ps1.nGroups.toNat := by
            have : ps1.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h); omega
          have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hngPos
          have hFind : ∀ k : Nat, k ≤ ps1.nGroups.toNat →
              j < (pbuf.gPtrWs.getD k 0#32).toNat →
              ∃ gc : Nat, gc < k ∧
                (pbuf.gPtrWs.getD gc 0#32).toNat ≤ j ∧
                j < (pbuf.gPtrWs.getD (gc + 1) 0#32).toNat := by
            intro k; induction k with
            | zero => intro _ hlt; rw [hG.2.2.2.2.2.2.1] at hlt; omega
            | succ k ih =>
              intro hk hlt
              by_cases hltK : j < (pbuf.gPtrWs.getD k 0#32).toNat
              · obtain ⟨gc, h1, h2, h3⟩ := ih (by omega) hltK
                exact ⟨gc, by omega, h2, h3⟩
              · exact ⟨k, by omega, by omega, hlt⟩
          obtain ⟨gc, hgcLt, h1, h2⟩ := hFind ps1.nGroups.toNat (Nat.le_refl _)
            (by rw [hG.2.2.2.2.2.2.2.1]; exact hj)
          have hF0 : (ps1.nGroups.toNat == 0) = false := beq_false_of_ne (by omega)
          exact hColsG gc (by omega) j
            (by unfold psGrpStart; simp [hF0]; exact h1)
            (by unfold psGrpEnd; simp [hF0]; exact h2)
        exact hJafterDual omG rgG outG s4G a2G vloG vhiG cnG mG hmeG1 hs4G ha2G hCG
          hAllColsG (fun P hVal => Or.inr (by rw [← hngN, ← hgEq]; exact hGrpCert P hVal)) hmG

public theorem ds_single_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr tolBits flags scrBuf : BitVec 64} {doScr : Bool}
    {pb cb wb : List UInt8}
    {pws cws certHdr betaWs thetaWs s4_0 a2_0 cacheVlo0 cacheVhi0 cacheCn0 w2nWs tailRem :
      List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outA : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m4 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLay : ParsedProbLayout probPtr pws ps1 pbuf) (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = cws.getD 0 0#64) (hflEq : flags = cws.getD 1 0#64)
    (_hdoScrEq : doScr = ((flags &&& 2#64) != 0#64))
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hflags13 : flags = 1#64 ∨ flags = 3#64) (hcwsEq : cws.length = 2 + ps1.p.toNat + ps1.n.toNat)
    (hbetaEq : betaWs = (cws.drop 2).take ps1.p.toNat)
    (hbetaL : betaWs.length = ps1.p.toNat) (hthetaL : thetaWs.length = ps1.n.toNat)
    (hw2nL : w2nWs.length = 2 * ps1.n.toNat) (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4)
    (hvloL0 : doScr = true → cacheVlo0.length = ps1.p.toNat)
    (hvhiL0 : doScr = true → cacheVhi0.length = ps1.p.toNat)
    (hcnL0 : doScr = true → cacheCn0.length = ps1.p.toNat)
    (hscrGeP : doScr = true → ps1.p.toNat ≤ scrBs0.length)
    (hscrBufEq : doScr = true →
      scrBuf = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64)
    (hpS4A : outA.pS4 = workPtr + 336#64) (hpA2A : outA.pA2_4 = workPtr + 368#64)
    (hpScrA : outA.pScreenOut = 0#64)
    (hpCacheA : (doScr = true →
      outA.pCacheVlo = workPtr + (400#64 + 2#64 * ps1.n * 8#64) ∧
      outA.pCacheVhi = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64 ∧
      outA.pCacheCn = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) ∧
      (doScr = false → outA.pCacheVlo = 0#64))
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' vlo' vhi' cn' w2n' : List (BitVec 64)) (scr' : List (BitVec 8)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 →
        (doScr = true → vlo'.length = ps1.p.toNat ∧ vhi'.length = ps1.p.toNat ∧
          cn'.length = ps1.p.toNat) → w2n'.length = 2 * ps1.n.toNat → scr'.length = scrBs0.length →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
          array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) w2n' ⋆
          (if doScr then
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vlo' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhi' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cn' ⋆
            array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scr'
           else emp) ⋆
          array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
            (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
          Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) → (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hm4A : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
        array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆ BwenDsOutMem (workPtr + 168#64) outA ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) w2nWs ⋆
        (if doScr then
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) cacheVlo0 ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) cacheVhi0 ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
          array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scrBs0
         else emp) ⋆
        array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
          (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
        Rtail) m4) :
    wp Γ Q X (dsSingleCoreSub certPtr workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p tolBits
      doScr (workPtr + 400#64) scrBuf) m4 := by
  unfold dsSingleCoreSub
  have hpM := hMeta.2.2.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  let coff : BitVec 64 := 400#64 + 2#64 * ps1.n * 8#64
  have hCacheLs0 : doScr = true → cacheVlo0.length = ps1.p.toNat ∧
      cacheVhi0.length = ps1.p.toNat ∧ cacheCn0.length = ps1.p.toNat :=
    fun h => ⟨hvloL0 h, hvhiL0 h, hcnL0 h⟩
  let Rset : Mem 64 → Prop :=
    array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) betaWs ⋆
    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆
    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
    array64 (workPtr + 400#64) w2nWs ⋆
    (if doScr then
      array64 (workPtr + coff) cacheVlo0 ⋆ array64 (workPtr + coff + ps1.p * 8#64) cacheVhi0 ⋆
      array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
      array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆
    array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
      (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆ Rtail
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call
        (vs := (workPtr + 64#64, certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
        (hSetup (workPtr + 64#64, certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ()) m4 _ X
          ⟨ps1, pbuf, thetaWs, outA, Rset, sep_cast hm4A (by dsimp only [Rset, coff]; ac_rfl),
           hMeta, hthetaL, fun okS out1 m5 hpS4 hpA2 hpCV1 hpCV2 hpCN hpScr hsb hm5 hokS => ?_⟩)
      obtain ⟨Rtail', hRtail', hm5T⟩ :
          ∃ Rtail' : Mem 64 → Prop,
            Rtail' =
              (array64 (workPtr + 400#64 +
                BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
                  (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
                    Rtail) ∧
            (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
              array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
                ps1.p] ⋆
              BwenDsOutMem (workPtr + 168#64) out1 ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) w2nWs ⋆
              (if doScr then
                array64 (workPtr + coff) cacheVlo0 ⋆
                array64 (workPtr + coff + ps1.p * 8#64) cacheVhi0 ⋆
                array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
                array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0
               else emp) ⋆ Rtail') m5 :=
        ⟨_, rfl, sep_cast hm5 (by dsimp only [Rset]; ac_rfl)⟩
      clear hm4A hm5
      have hRejoin' : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
          (s4' a2' vlo' vhi' cn' w2n' : List (BitVec 64)) (scr' : List (BitVec 8)) (m' : Mem 64),
          hdr.length = 8 → s4'.length = 4 → a2'.length = 4 →
          (doScr = true → vlo'.length = ps1.p.toNat ∧ vhi'.length = ps1.p.toNat ∧
            cn'.length = ps1.p.toNat) →
          w2n'.length = 2 * ps1.n.toNat → scr'.length = scrBs0.length →
          (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
            array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
            array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
            array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
            array64 (workPtr + 400#64) w2n' ⋆
            (if doScr then
              array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vlo' ⋆
              array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhi' ⋆
              array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cn' ⋆
              array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scr'
             else emp) ⋆ Rtail') m' →
          ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
            (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' :=
        fun hdr out' s4' a2' vlo' vhi' cn' w2n' scr' m' h1 h2 h3 h4 h5 h6 hm' =>
          hRejoin hdr out' s4' a2' vlo' vhi' cn' w2n' scr' m' h1 h2 h3 h4 h5 h6
            (by rw [hRtail'] at hm'; exact sep_cast hm' (by ac_rfl))
      cases okS
      · obtain ⟨Rs1, hRs1, hmS1⟩ :
            ∃ Rs1 : Mem 64 → Prop,
              Rs1 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                array64 (certPtr + 16#64) betaWs ⋆
                  array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                array64 (workPtr + 400#64) w2nWs ⋆
                (if doScr then
                  array64 (workPtr + coff) cacheVlo0 ⋆
                    array64 (workPtr + coff + ps1.p * 8#64) cacheVhi0 ⋆
                  array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
                  array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆
                    Rtail') ∧
              (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                ps1.n, ps1.p] ⋆
               array64 (workPtr + 168#64) out1.toWords ⋆ Rs1) m5 := by
          unfold BwenDsOutMem at hm5T; exact ⟨_, rfl, sep_cast hm5T (by ac_rfl)⟩
        unfold BwenDsOutStruct.toWords at hmS1; clear hm5T
        have hLift : ∀ m' : Mem 64,
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out1.errCode, 0#64, ps1.n,
              ps1.p] ⋆
             array64 (workPtr + 168#64) out1.toWords ⋆ Rs1) m' →
            Q (0#64, ()) m' := fun m' hm' => by
          rw [hRs1] at hm'
          obtain ⟨wb', hl', _, hm''⟩ := hRejoin'
            [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out1.errCode, 0#64, ps1.n, ps1.p]
            out1 s4_0 a2_0 cacheVlo0 cacheVhi0 cacheCn0 w2nWs scrBs0 m' rfl hs4L0 ha2L0 hCacheLs0
              hw2nL rfl
            (by unfold BwenDsOutMem; exact sep_cast hm' (by dsimp only [coff]; ac_rfl))
          exact hRet0 wb' m' hl' hm''
        sym => fsteps; tactic =>
          refine hLift _ ?_
          dsimp only [BwenDsOutStruct.toWords, ivNInfBits, ivPInfBits, bwenErrBadBuf] at *
          framecalc
      have hCtx := hokS rfl
      have hpS4_1 : out1.pS4 = workPtr + 336#64 := hpS4.trans hpS4A
      have hpA2_1 : out1.pA2_4 = workPtr + 368#64 := hpA2.trans hpA2A
      have hpScr_1 : out1.pScreenOut = 0#64 := hpScr.trans hpScrA
      have hpCache1 : (doScr = true →
          out1.pCacheVlo = workPtr + coff ∧ out1.pCacheVhi = workPtr + coff + ps1.p * 8#64 ∧
          out1.pCacheCn = workPtr + coff + 2#64 * ps1.p * 8#64) ∧
          (doScr = false → out1.pCacheVlo = 0#64) :=
        ⟨fun h =>
          ⟨hpCV1.trans (hpCacheA.1 h).1, hpCV2.trans (hpCacheA.1 h).2.1,
            hpCN.trans (hpCacheA.1 h).2.2⟩,
         fun h => hpCV1.trans (hpCacheA.2 h)⟩
      -- Helper to bridge flat `(s4, a2, vlo, vhi, cn)` <-> `DsAuxMem` cleanly even if `workPtr +
      -- coff = 0#64`!
      let useCache : Bool := doScr && (workPtr + coff != 0#64)
      have hUseCacheP : (out1.pCacheVlo = 0#64) ↔ (useCache = false) := by
        cases hdo : doScr
        · simp [useCache, hdo, hpCache1.2 hdo]
        · have h1 := (hpCache1.1 hdo).1; simp [useCache, hdo, h1]
      let auxExtra (vlo vhi cn : List (BitVec 64)) : Mem 64 → Prop :=
        if doScr then
          (if workPtr + coff = 0#64 then
            array64 (workPtr + coff) vlo ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhi ⋆
            array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn else emp) ⋆
          array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0
        else emp
      have hPackAux : ∀ (out' : BwenDsOutStruct) (s4' a2' vlo' vhi' cn' : List (BitVec 64)),
          DsOutMetaEq out' out1 →
          (array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
           (if doScr then
             array64 (workPtr + coff) vlo' ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhi' ⋆
             array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn' ⋆
             array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp)) =
          (DsAuxMem out' ⟨s4', a2', if useCache then vlo' else [], if useCache then vhi' else [],
             if useCache then cn' else [], []⟩ ⋆
               auxExtra vlo' vhi' cn') := fun out' s4' a2' vlo' vhi' cn' hme' => by
        rw [dsAuxMem_eq_of_meta _ hme']; unfold DsAuxMem auxExtra
        rw [hpS4_1, hpA2_1, hpScr_1]
        cases hdo : doScr
        · simp [hpCache1.2 hdo, sep_emp]
        · obtain ⟨h1, h2, h3⟩ := hpCache1.1 hdo
          by_cases h0 : workPtr + coff = 0#64
          · simp [h0, h1, sep_emp]
          · simp [useCache, hdo, h0, h1, h2, h3, sep_emp]; ac_rfl
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJafterDual : ∀ (omegaHi regHi : BitVec 64) (out2 : BwenDsOutStruct)
              (s4' a2' vlo' vhi' cn' : List (BitVec 64)) (m6 : Mem 64),
              DsOutMetaEq out2 out1 → s4'.length = 4 → a2'.length = 4 →
              (doScr = true → vlo'.length = ps1.p.toNat ∧ vhi'.length = ps1.p.toNat ∧
                cn'.length = ps1.p.toNat) →
              (∀ j : Nat, j < ps1.p.toNat →
                ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
                ColBoxFeas pbuf j (betaWs.getD j 0#64)) →
              (∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
                (ps1.nGroups = 0#64 ∧
                  BwenSliceCertified P betaWs thetaWs 0 ps1.p.toNat omegaHi regHi) ∨
                GroupSliceCertified P betaWs thetaWs 0 (psEffNg ps1) omegaHi regHi) →
              (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                array64 (certPtr + 16#64) betaWs ⋆
                  array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                  ps1.n, ps1.p] ⋆
                BwenDsOutMem (workPtr + 168#64) out2 ⋆
                array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
                array64 (workPtr + 400#64) w2nWs ⋆
                (if doScr then
                  array64 (workPtr + coff) vlo' ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhi' ⋆
                  array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn' ⋆
                  array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆
                    Rtail') m6 →
              J (omegaHi, regHi, ()) m6 := by
            intro omegaHi regHi out2 s4' a2' vlo' vhi' cn' m6 hme2 hs4' ha2' hC' hAllCols hDualBlk
              hm6
            apply hJ (omegaHi, regHi, ()) m6
            dsimp only [coff] at hm6
            fsplit_wp (ds_single_after_dual_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize hScreen
              hpwsB hcwsB hLay hMeta htolEq hflEq htolF htolNN hflags13 hcwsEq hbetaEq
              hbetaL hthetaL hw2nL hs4' ha2' hC'
              hscrGeP hscrBufEq
              (fun h =>
                ⟨hme2.2.2.2.2.2.1.trans (hpCache1.1 h).1,
                  hme2.2.2.2.2.2.2.1.trans (hpCache1.1 h).2.1,
                         hme2.2.2.2.2.2.2.2.1.trans (hpCache1.1 h).2.2⟩)
              hAllCols hDualBlk hRet0 hRejoin' hQ hm6)
          clear hJ
          have h5Flat : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
              array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
                ps1.p] ⋆
              BwenDsOutMem (workPtr + 168#64) out1 ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) w2nWs ⋆
              (if doScr then
                array64 (workPtr + coff) cacheVlo0 ⋆
                array64 (workPtr + coff + ps1.p * 8#64) cacheVhi0 ⋆
                array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
                array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0
               else emp) ⋆ Rtail') m5 := fun () => hm5T
          unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm5T
          sym =>
            fsteps_nogrp
            · ftactic =>
                clear hm5T
                have hm5Flat := h5Flat ()
                have hng0 : ps1.nGroups = 0#64 := by assumption
                have hm5Aux : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
                  array64 (certPtr + 16#64) betaWs ⋆
                    array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                      BwenDsOutMem (workPtr + 168#64) out1 ⋆
                    DsAuxMem out1 ⟨s4_0, a2_0, if useCache then cacheVlo0 else [],
                      if useCache then cacheVhi0 else [],
                      if useCache then cacheCn0 else [], []⟩ ⋆
                    (array64 certPtr certHdr ⋆
                     array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                       ps1.n, ps1.p] ⋆
                     array64 (workPtr + 400#64) w2nWs ⋆ auxExtra cacheVlo0 cacheVhi0 cacheCn0 ⋆
                       Rtail')) m5 := by
                  have hp :=
                    hPackAux out1 s4_0 a2_0 cacheVlo0 cacheVhi0 cacheCn0 (dsOutMetaEq_refl out1)
                  have h1 : ((array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                      (if doScr then
                        array64 (workPtr + coff) cacheVlo0 ⋆
                          array64 (workPtr + coff + ps1.p * 8#64) cacheVhi0 ⋆
                        array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
                        array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp)) ⋆
                      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                       array64 (certPtr + 16#64) betaWs ⋆
                         array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                         0#64, ps1.n, ps1.p] ⋆
                       BwenDsOutMem (workPtr + 168#64) out1 ⋆ array64 (workPtr + 400#64) w2nWs ⋆
                         Rtail')) m5 :=
                    sep_cast hm5Flat (by ac_rfl)
                  rw [hp] at h1; exact sep_cast h1 (by ac_rfl)
                clear hm5Flat
                refine head_wp_call
                  (vs := (workPtr + 64#64, 0#64, ps1.p, certPtr + 16#64,
                    certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
                  (hBwenSlice (workPtr + 64#64, 0#64, ps1.p, certPtr + 16#64, certPtr + 16#64 +
                    ps1.p * 8#64, workPtr + 168#64, ()) m5 _ X
                    ⟨ps1, pbuf, betaWs, thetaWs, out1, _, _, hm5Aux,
                     hMeta, hCtx, hbetaL, Nat.zero_le _, Nat.le_refl _, hs4L0, ha2L0,
                     fun hne => by
                       have huT : useCache = true := by
                         cases hu : useCache
                         · exact absurd (hUseCacheP.mpr hu) hne
                         · rfl
                       have hdsT : doScr = true := by simp [useCache] at huT; exact huT.1
                       simp [huT, hvloL0 hdsT, hvhiL0 hdsT, hcnL0 hdsT],
                     fun hne => absurd hpScr_1 hne,
                     fun okB out2 ab2 m6 hme2 hs42 ha22 hv12 hv22 hcn2 _ hm6 hokB => ?_⟩)
                let vlo2 := if useCache then ab2.vloWs else cacheVlo0
                let vhi2 := if useCache then ab2.vhiWs else cacheVhi0
                let cn2 := if useCache then ab2.cnWs else cacheCn0
                have hC2 : doScr = true → vlo2.length = ps1.p.toNat ∧ vhi2.length = ps1.p.toNat ∧
                  cn2.length = ps1.p.toNat := fun hds => by
                  by_cases hu : useCache = true
                  · simp [vlo2, vhi2, cn2, hu, hv12, hv22, hcn2, hvloL0 hds, hvhiL0 hds, hcnL0 hds]
                  · have huF : useCache = false := Bool.eq_false_iff.mpr hu
                    simp [vlo2, vhi2, cn2, huF, hvloL0 hds, hvhiL0 hds, hcnL0 hds]
                have hm6Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                    array64 (certPtr + 16#64) betaWs ⋆
                      array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                      ps1.n, ps1.p] ⋆
                    BwenDsOutMem (workPtr + 168#64) out2 ⋆
                    array64 (workPtr + 336#64) ab2.s4Ws ⋆ array64 (workPtr + 368#64) ab2.a2Ws ⋆
                    array64 (workPtr + 400#64) w2nWs ⋆
                    (if doScr then
                      array64 (workPtr + coff) vlo2 ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhi2 ⋆
                      array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn2 ⋆
                      array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆
                        Rtail') m6 := by
                  have hEqAux : (DsAuxMem out2 ab2 ⋆ auxExtra cacheVlo0 cacheVhi0 cacheCn0) =
                      (DsAuxMem out2 ⟨ab2.s4Ws, ab2.a2Ws, if useCache then vlo2 else [],
                        if useCache then vhi2 else [],
                        if useCache then cn2 else [], []⟩ ⋆ auxExtra vlo2 vhi2 cn2) := by
                    rw [dsAuxMem_eq_of_meta _ hme2, dsAuxMem_eq_of_meta _ hme2]
                    unfold DsAuxMem auxExtra; rw [hpS4_1, hpA2_1, hpScr_1]
                    cases hdo : doScr
                    · simp [hpCache1.2 hdo, sep_emp]
                    · obtain ⟨h1, _, _⟩ := hpCache1.1 hdo
                      by_cases h0 : workPtr + coff = 0#64
                      · simp [useCache, h0, h1, vlo2, vhi2, cn2, sep_emp]
                      · simp [useCache, hdo, h0, h1, vlo2, vhi2, cn2, sep_emp]
                  have h1 : ((DsAuxMem out2 ab2 ⋆ auxExtra cacheVlo0 cacheVhi0 cacheCn0) ⋆
                      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                       array64 (certPtr + 16#64) betaWs ⋆
                         array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                         0#64, ps1.n, ps1.p] ⋆
                       BwenDsOutMem (workPtr + 168#64) out2 ⋆ array64 (workPtr + 400#64) w2nWs ⋆
                         Rtail')) m6 :=
                    sep_cast hm6 (by ac_rfl)
                  rw [hEqAux, ← hPackAux out2 ab2.s4Ws ab2.a2Ws vlo2 vhi2 cn2 hme2] at h1
                  exact sep_cast h1 (by ac_rfl)
                clear hm5Aux hm6
                cases okB
                · obtain ⟨Rb1, hRb1, hmB1⟩ :
                      ∃ Rb1 : Mem 64 → Prop,
                        Rb1 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                          array64 (certPtr + 16#64) betaWs ⋆
                            array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                          array64 (workPtr + 336#64) ab2.s4Ws ⋆
                            array64 (workPtr + 368#64) ab2.a2Ws ⋆
                          array64 (workPtr + 400#64) w2nWs ⋆
                          (if doScr then
                            array64 (workPtr + coff) vlo2 ⋆
                              array64 (workPtr + coff + ps1.p * 8#64) vhi2 ⋆
                            array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn2 ⋆
                            array (t := i8) (workPtr + coff +
                              3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆ Rtail') ∧
                        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                          0#64, ps1.n, ps1.p] ⋆
                         array64 (workPtr + 168#64) out2.toWords ⋆ Rb1) m6 := by
                    unfold BwenDsOutMem at hm6Flat; exact ⟨_, rfl, sep_cast hm6Flat (by ac_rfl)⟩
                  unfold BwenDsOutStruct.toWords at hmB1; clear hm6Flat
                  have hLift : ∀ m' : Mem 64,
                      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out2.errCode,
                        0#64, ps1.n, ps1.p] ⋆
                       array64 (workPtr + 168#64) out2.toWords ⋆ Rb1) m' →
                      Q (0#64, ()) m' := fun m' hm' => by
                    rw [hRb1] at hm'
                    obtain ⟨wb', hl', _, hm''⟩ := hRejoin'
                      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out2.errCode, 0#64, ps1.n, ps1.p]
                      out2 ab2.s4Ws ab2.a2Ws vlo2 vhi2 cn2 w2nWs scrBs0 m' rfl hs42 ha22 hC2 hw2nL
                        rfl
                      (by unfold BwenDsOutMem; exact sep_cast hm' (by dsimp only [coff]; ac_rfl))
                    exact hRet0 wb' m' hl' hm''
                  sym => fsteps; tactic =>
                    refine hLift _ ?_
                    dsimp only [BwenDsOutStruct.toWords, ivNInfBits, ivPInfBits,
                      bwenErrBadBuf] at *; framecalc
                obtain ⟨_, _, hColsB, hSliceB⟩ := hokB rfl
                have h6Flat : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                    array64 (certPtr + 16#64) betaWs ⋆
                      array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                      ps1.n, ps1.p] ⋆
                    BwenDsOutMem (workPtr + 168#64) out2 ⋆
                    array64 (workPtr + 336#64) ab2.s4Ws ⋆ array64 (workPtr + 368#64) ab2.a2Ws ⋆
                    array64 (workPtr + 400#64) w2nWs ⋆
                    (if doScr then
                      array64 (workPtr + coff) vlo2 ⋆ array64 (workPtr + coff + ps1.p * 8#64) vhi2 ⋆
                      array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn2 ⋆
                      array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0 else emp) ⋆
                        Rtail') m6 := fun () => hm6Flat
                unfold BwenDsOutMem BwenDsOutStruct.toWords at hm6Flat
                sym => fsteps_nogrp; tactic =>
                  exact hJafterDual out2.partial_conj_hi out2.partial_reg_hi out2 ab2.s4Ws ab2.a2Ws
                    vlo2 vhi2 cn2 m6
                    hme2 hs42 ha22 hC2 (fun j hj => hColsB j (Nat.zero_le _) hj)
                    (fun P hVal => Or.inl ⟨hng0, hSliceB P hVal⟩) (h6Flat ())
            · ftactic =>
                clear hm5T
                have hm5Flat := h5Flat ()
                have hngNe : ps1.nGroups ≠ 0#64 := by assumption
                fsplit_wp (ds_single_grp_loop_wp hAddHi hGrpEval hMeta hCtx hbetaL hw2nL
                  hs4L0 ha2L0 hCacheLs0 hpS4_1 hpA2_1 hpScr_1 hpCache1 hngNe
                  hRet0 hRejoin' hJafterDual hm5Flat)


end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingleCore
