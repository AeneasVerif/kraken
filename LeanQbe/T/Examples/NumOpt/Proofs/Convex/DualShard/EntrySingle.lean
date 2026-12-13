/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntryWorkerReduce
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntrySingleCore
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
# `NumOpt.Proofs.DualShard.EntrySingle`: Single-Call 1-Pass Fused Checker WP Proof (`<= std3`)

Verifies `bwen_dual_shard_check_single_bytes` (`bwen_dual_shard.h`) with `0` `sorry` and `0`
`maxHeartbeats` overrides, establishing `BwenDsSingleWitness` (`decodeProbWords pws = some P` +
`UnifiedCertWitness`) directly!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingle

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
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingleCore
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind


/-! ## 2. Entry Slice (`dsSingleEntrySlice`) & `bwen_dual_shard_check_single_bytes_wp` -/

private c0_subexpr_slice! dsSingleOutInitSlice1 from bwen_dual_shard_check_single_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF] cut [k at [to_store 7, storeSkip]]

private c0_subexpr_slice! dsSingleOutInitSlice2 from bwen_dual_shard_check_single_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_store 7, storeSkip] cut [k at [to_group 1]]

private c0_subexpr_slice! dsSingleEntrySlice from bwen_dual_shard_check_single_bytes_body at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_jnz 5, jnzF]]

private c0_subexpr! dsSinglePostParseSub from bwen_dual_shard_check_single_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group]

private c0_subexpr! dsSinglePostMetaSub from bwen_dual_shard_check_single_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT]

private c0_subexpr! dsSingleSetupScrSub from bwen_dual_shard_check_single_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group]

private theorem dsSingleSplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_dual_shard_check_single_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      dsSingleEntrySlice p0 p2 p3 p4 p5 (fun fixedSz =>
        dsSingleOutInitSlice1 p4 (fun probOut outOut =>
          dsSingleOutInitSlice2 outOut
            (dsSinglePostParseSub p0 p1 p2 p3 p4 p5 fixedSz probOut outOut))) := rfl

private theorem ds_single_out_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr : BitVec 64} {out0 : BwenDsOutStruct} {Rpre : Mem 64 → Prop} {m8 : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (BwenDsOutMem (workPtr + 168#64) out0 ⋆ Rpre) m8)
    (hK : ∀ m2 : Mem 64,
      (BwenDsOutMem (workPtr + 168#64) { out0 with
        pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
        pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
        pScreenOut := 0#64, screenBase := 0#64,
        D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
        certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk } ⋆ Rpre) m2 →
      wp Γ Q X (k (workPtr + 64#64) (workPtr + 168#64)) m2) :
    wp Γ Q X (dsSingleOutInitSlice1 workPtr (fun probOut outOut =>
      dsSingleOutInitSlice2 outOut (k probOut outOut))) m8 := by
  unfold dsSingleOutInitSlice1
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
    certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk }
  obtain ⟨Rf1, hRf1, hmSp1⟩ :
      ∃ Rf1 : Mem 64 → Prop,
        Rf1 = (array64 (workPtr + 168#64) [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
          array64 (workPtr + 200#64) [out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi,
            out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi] ⋆
          array64 (workPtr + 312#64) [out0.certified, out0.screenedCount, out0.errCode] ⋆ Rpre) ∧
        (array64 (workPtr + 256#64) [out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi,
          out0.pCacheCn, out0.pScreenOut, out0.screenBase] ⋆ Rf1) m8 := by
    refine ⟨_, rfl, ?_⟩
    rw [dsOutMem_split4] at hm
    have h1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
    have h2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
    have h3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
    rw [h1, h2, h3] at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_bind_mem
        (array64 (workPtr + 256#64) [workPtr + 336#64, workPtr + 368#64, 0#64, 0#64, 0#64, 0#64,
          0#64] ⋆ Rf1)
        (by framecalc) fun m1 hm1 => ?_
      clear hmSp1
      obtain ⟨Rf2, hRf2, hmSp2⟩ :
          ∃ Rf2 : Mem 64 → Prop,
            Rf2 = (array64 (workPtr + 200#64) [out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi,
              out0.ct_hi,
              out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi] ⋆
              array64 (workPtr + 256#64) [workPtr + 336#64, workPtr + 368#64, 0#64, 0#64, 0#64,
                0#64, 0#64] ⋆
              Rpre) ∧
            (array64 (workPtr + 168#64) [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
             array64 (workPtr + 312#64) [out0.certified, out0.screenedCount, out0.errCode] ⋆
               Rf2) m1 := by
        rw [hRf1] at hm1; exact ⟨_, rfl, sep_cast hm1 (by ac_rfl)⟩
      clear hm1
      have hLift : ∀ m2 : Mem 64,
          (array64 (workPtr + 168#64) [ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits] ⋆
           array64 (workPtr + 312#64) [0#64, 0#64, bwenErrOk] ⋆ Rf2) m2 →
          (BwenDsOutMem (workPtr + 168#64) outInit ⋆ Rpre) m2 := fun m2 hmPost => by
        rw [hRf2] at hmPost; rw [dsOutMem_split4]
        have h1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
        have h2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
        have h3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
        rw [h1, h2, h3]; exact sep_cast hmPost (by dsimp only [outInit]; ac_rfl)
      sym =>
        fsteps_nogrp
        tactic =>
          refine hK _ (hLift _ ?_)
          dsimp only [ivNInfBits, ivPInfBits, bwenErrOk]; framecalc

private theorem ds_single_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) mem)
    (hclen : clen.toNat = cb.length) (hwlen : wlen.toNat = wb.length)
    (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hK : ∀ (cws wws : List (BitVec 64)) (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct)
        (s4_0 a2_0 tailW : List (BitVec 64)) (m8 : Mem 64),
        8 * wws.length = wb.length → 50 ≤ wws.length →
        8 * cws.length = cb.length → bytes64 cws = cb → 8 * cws.length ≤ 2 ^ 64 → 2 ≤ cws.length →
        s4_0.length = 4 → a2_0.length = 4 → tailW.length = wws.length - 50 →
        (BwenDsOutMem (workPtr + 168#64) out0 ⋆
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆
           array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
             0#64] ⋆
           BwenProbMem (workPtr + 64#64) ps0 ⋆
           array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
           array64 (workPtr + 400#64) tailW ⋆ R)) m8 →
        wp Γ Q X (k 400#64) m8) :
    wp Γ Q X (dsSingleEntrySlice probPtr certPtr clen workPtr wlen k) mem := by
  unfold dsSingleEntrySlice
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  by_cases hw0 : workPtr = 0#64
  · subst hw0; sym => fsteps; tactic => exact hRet0 wb mem rfl hm
  by_cases hw64 : wlen.toNat < 64
  · sym => fsteps; tactic => exact hRet0 wb mem rfl hm
  by_cases hwal : ((workPtr ||| wlen) &&& 7#64) ≠ 0#64
  · sym => fsteps; tactic => exact hRet0 wb mem rfl hm
  have hwal : ((workPtr ||| wlen) &&& 7#64) = 0#64 := Decidable.byContradiction hwal
  have hwMod8 : wb.length % 8 = 0 := by rw [← hwlen]; exact mod8_of_or_and7_ds workPtr wlen hwal
  obtain ⟨wws, hwwsL, hwwsB⟩ := GrindCheckers.Common.exists_words64 (wb.length / 8) wb (by omega)
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
  have hwwsGe8 : 8 ≤ wws.length := by omega
  have hFailInit : ∀ (m' : Mem 64),
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
          0#64] ⋆
        array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m' →
      Q (0#64, ()) m' := fun m' hm' => by
    let wws' :=
      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ++ wws.drop 8
    refine hRet0 (bytes64 wws') m' (by rw [bytes64_length_ds]; simp [wws']; omega) ?_
    rw [← array64_eq_bytes workPtr wws' (by simp [wws']; omega),
      array64_append workPtr _ (wws.drop 8)]
    exact sep_cast hm' (by ac_rfl)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, Rw8, hRw8, hmW8⟩ :
      ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (Rw8 : Mem 64 → Prop),
        Rw8 = (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) ∧
        (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ Rw8) mem := by
    have htk8 : wws.take 8 = [wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
        wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64] := by
      match wws, hwwsGe8 with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
    refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, _, rfl, ?_⟩
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws, array64_split_at workPtr wws 8 hwwsGe8,
      htk8] at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, w1, w2, w3, w4, w5, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic => framecalc) fun _ m1 hm1 => ?_
      clear hmW8; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, ivNInfBits, w2, w3, w4, w5, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits] at *; framecalc) fun _ m2 hm2 => ?_
      clear hm1; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, ivNInfBits, ivPInfBits, w3, w4, w5, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits] at *; framecalc) fun _ m3 hm3 => ?_
      clear hm2; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, w4, w5, w6,
        w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits] at *; framecalc) fun _ m4 hm4 => ?_
      clear hm3; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        w5, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc) fun _ m5 hm5 => ?_
      clear hm4; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc) fun _ m6 hm6 => ?_
      clear hm5; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc) fun _ m7 hm7 => ?_
      clear hm6; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc) fun _ m8 hm8 => ?_
      clear hm7
      have hFailPre : Q (0#64, ()) m8 := by
        rw [hRw8] at hm8; exact hFailInit m8 (sep_cast hm8 (by ac_rfl))
      by_cases hp0 : probPtr = 0#64
      · subst hp0; sym => fsteps_nogrp; tactic => exact hFailPre
      by_cases hb0 : certPtr = 0#64
      · subst hb0; sym => fsteps_nogrp; tactic => exact hFailPre
      by_cases hbMin : clen.toNat < 16
      · sym => fsteps_nogrp; tactic => exact hFailPre
      by_cases hbal : ((certPtr ||| clen) &&& 7#64) ≠ 0#64
      · sym => fsteps_nogrp; tactic => exact hFailPre
      have hbal : ((certPtr ||| clen) &&& 7#64) = 0#64 := Decidable.byContradiction hbal
      by_cases hw400 : wlen.toNat < 400
      · sym => fsteps_nogrp; tactic => exact hFailPre
      have hbMod8 : cb.length % 8 = 0 := by rw [← hclen]; exact mod8_of_or_and7_ds certPtr clen hbal
      obtain ⟨cws, hcwsL, hcwsB⟩ :=
        GrindCheckers.Common.exists_words64 (cb.length / 8) cb (by omega)
      have h8cws : 8 * cws.length ≤ 2 ^ 64 := by omega
      have hcwsGe2 : 2 ≤ cws.length := by omega
      have hwwsGe50 : 50 ≤ wws.length := by omega
      obtain ⟨ps0, out0, s4_0, a2_0, tailW, hs4L0, ha2L0, htailL, hmFixed⟩ :
          ∃ (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct) (s4_0 a2_0 tailW : List (BitVec 64)),
            s4_0.length = 4 ∧ a2_0.length = 4 ∧ tailW.length = wws.length - 50 ∧
            (bytes probPtr pb ⋆ bytes certPtr cb ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
                0#64] ⋆
              BwenProbMem (workPtr + 64#64) ps0 ⋆ BwenDsOutMem (workPtr + 168#64) out0 ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ R) m8 := by
        let wws1 : List (BitVec 64) :=
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ++ wws.drop 8
        have hwws1L : wws1.length = wws.length := by simp [wws1]; omega
        have hmArr : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr wws1 ⋆ R) m8 := by
          rw [hRw8] at hm8; rw [array64_append workPtr _ (wws.drop 8)]
          exact sep_cast hm8 (by ac_rfl)
        rw [work_ds_fixed_split workPtr wws1 (by omega)] at hmArr
        refine ⟨bwenProbOfListDs ((wws1.drop 8).take 13), bwenDsOutOfList ((wws1.drop 21).take 21),
          (wws1.drop 42).take 4, (wws1.drop 46).take 4, wws1.drop 50,
          by simp [hwws1L]; omega, by simp [hwws1L]; omega, by simp [hwws1L], ?_⟩
        have htk8 : wws1.take 8 =
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] := rfl
        rw [htk8] at hmArr; exact sep_cast hmArr (by ac_rfl)
      clear hm8 hFailPre hFailInit
      sym =>
        fsteps_nogrp
        tactic =>
          exact hK cws wws ps0 out0 s4_0 a2_0 tailW m8 (by omega) hwwsGe50
            (by omega) hcwsB h8cws hcwsGe2 hs4L0 ha2L0 htailL (sep_cast hmFixed (by ac_rfl))

private theorem bv64_add_ofNat8_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 (8 * (x + y)) = a + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 (8 * y) := by
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem bv64_ofNat8_mul_const (c : Nat) (x : BitVec 64) :
    BitVec.ofNat 64 (8 * (c * x.toNat)) = BitVec.ofNat 64 c * x * 8#64 := by
  rw [show 8 * (c * x.toNat) = c * x.toNat * 8 by omega]
  rw [BitVec.ofNat_mul, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bv64_add_p8 (a p : BitVec 64) :
    a + BitVec.ofNat 64 (8 * p.toNat) = a + p * 8#64 :=
  (addr_mul8 a p p.toNat rfl).symm

private theorem bv64_add_2p8 (a p : BitVec 64) :
    a + p * 8#64 + BitVec.ofNat 64 (8 * p.toNat) = a + 2#64 * p * 8#64 := by
  rw [← bv64_add_p8, ← bv64_add_ofNat8_add, show p.toNat + p.toNat = 2 * p.toNat by omega,
    bv64_ofNat8_mul_const 2 p]

private theorem bv64_add_3p8 (a p : BitVec 64) :
    a + 2#64 * p * 8#64 + BitVec.ofNat 64 (8 * p.toNat) = a + 3#64 * p * 8#64 := by
  rw [← bv64_ofNat8_mul_const 2 p, ← bv64_add_ofNat8_add,
    show 2 * p.toNat + p.toNat = 3 * p.toNat by omega, bv64_ofNat8_mul_const 3 p]

private theorem ds_single_setup_scr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3b : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec)
    (hwlen : wlen.toNat = wb.length) (hwwsL : 8 * wws.length = wb.length)
    (hcwsB : bytes64 cws = cb) (h8cws : 8 * cws.length ≤ 2 ^ 64)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpS4_0 : outInit.pS4 = workPtr + 336#64) (hpA2_0 : outInit.pA2_4 = workPtr + 368#64)
    (hpCV1_0 : outInit.pCacheVlo = 0#64) (hpScr_0 : outInit.pScreenOut = 0#64)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htolF : f64IsFinite (cws.getD 0 0#64) = true) (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64))
    (hflags13 : cws.getD 1 0#64 = 1#64 ∨ cws.getD 1 0#64 = 3#64)
    (hcwsEq : cws.length = 2 + ps1.p.toNat + ps1.n.toNat)
    (hwReq : 400 + 2 * ps1.n.toNat * 8 +
        (if ((cws.getD 1 0#64) &&& 2#64) != 0#64 then 3 * ps1.p.toNat * 8 +
          bwenAlign8 ps1.p.toNat else 0) ≤ wlen.toNat)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hm3bFull : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b) :
    wp Γ Q X (dsSingleSetupScrSub certPtr workPtr 400#64 (workPtr + 64#64) (workPtr + 168#64)
      ps1.n ps1.p (cws.getD 0 0#64) (((cws.getD 1 0#64) &&& 2#64) != 0#64) (workPtr +
        400#64)) m3b := by
  unfold dsSingleSetupScrSub
  have hnM := hMeta.2.1; have hpM := hMeta.2.2.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  let tolBits := cws.getD 0 0#64
  let flags := cws.getD 1 0#64
  let certHdr := [tolBits, flags]
  let betaWs := (cws.drop 2).take ps1.p.toNat
  let thetaWs := (cws.drop (2 + ps1.p.toNat)).take ps1.n.toNat
  have hcwsGe2 : 2 ≤ cws.length := by omega
  have hbetaL : betaWs.length = ps1.p.toNat := by simp [betaWs]; omega
  have hthetaL : thetaWs.length = ps1.n.toNat := by simp [thetaWs]; omega
  have hCertSplit : array64 certPtr cws =
      (array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) betaWs ⋆
       array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs) := by
    rw [array64_split_at certPtr cws 2 hcwsGe2,
        array64_split_at _ (cws.drop 2) ps1.p.toNat (by simp; omega)]
    have htk2 : cws.take 2 = certHdr := by
      dsimp only [certHdr, tolBits, flags]
      match cws, hcwsGe2 with | _ :: _ :: _, _ => rfl
    have hthEq : (cws.drop 2).drop ps1.p.toNat = thetaWs := by
      rw [List.drop_drop]; dsimp only [thetaWs]
      rw [List.take_of_length_le (by simp; omega)]
    have haddr : certPtr + BitVec.ofNat 64 (8 * 2) + BitVec.ofNat 64 (8 * ps1.p.toNat) =
        certPtr + 16#64 + ps1.p * 8#64 := (addr_mul8 (certPtr + 16#64) ps1.p ps1.p.toNat rfl).symm
    rw [htk2, hthEq, show certPtr + BitVec.ofNat 64 (8 * 2) = certPtr + 16#64 from rfl, haddr]
    ac_rfl
  let doScr : Bool := (flags &&& 2#64) != 0#64
  let scrWords := if doScr then bwenAlign8 ps1.p.toNat / 8 else 0
  let coff : BitVec 64 := 400#64 + 2#64 * ps1.n * 8#64
  let outA : BwenDsOutStruct :=
    if doScr then { outInit with
      pCacheVlo := workPtr + coff,
      pCacheVhi := workPtr + coff + ps1.p * 8#64,
      pCacheCn := workPtr + coff + 2#64 * ps1.p * 8#64 }
    else outInit
  have hw2nFit : 2 * ps1.n.toNat ≤ tailW.length := by
    have hge0 : 0 ≤ (if doScr then 3 * ps1.p.toNat * 8 + bwenAlign8 ps1.p.toNat else 0) :=
      Nat.zero_le _
    dsimp only [doScr, flags] at hge0; omega
  let w2nWs := tailW.take (2 * ps1.n.toNat)
  let after2n := tailW.drop (2 * ps1.n.toNat)
  have hw2nL : w2nWs.length = 2 * ps1.n.toNat := by simp [w2nWs]; omega
  let cacheVlo0 := if doScr then after2n.take ps1.p.toNat else []
  let cacheVhi0 := if doScr then (after2n.drop ps1.p.toNat).take ps1.p.toNat else []
  let cacheCn0 := if doScr then (after2n.drop (2 * ps1.p.toNat)).take ps1.p.toNat else []
  let scrBs0 : List (BitVec 8) :=
    if doScr then (bytes64 ((after2n.drop (3 * ps1.p.toNat)).take scrWords)).map UInt8.toBitVec else
      []
  let tailRem := if doScr then after2n.drop (3 * ps1.p.toNat + scrWords) else after2n
  have hfitScrAll : doScr = true →
    3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 ≤ after2n.length := fun hds => by
    have hreq' := hwReq
    dsimp only [doScr, flags] at hds
    rw [hds] at hreq'; simp only [↓reduceIte] at hreq'
    unfold bwenAlign8 at hreq' ⊢
    simp only [after2n, List.length_drop]; omega
  have hRejoin : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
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
          array64 (workPtr + coff) vlo' ⋆
          array64 (workPtr + coff + ps1.p * 8#64) vhi' ⋆
          array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn' ⋆
          array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scr'
         else emp) ⋆
        array64 (workPtr + 400#64 +
          BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
            (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
        Rtail) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' s4' a2' vlo' vhi' cn' w2n' scr' m' hh hs4' ha2' hC' hw2' hsc' hm'
    rcases hflags13 with hfl1 | hfl3
    · have hdsF : doScr = false := by dsimp only [doScr, flags]; rw [hfl1]; rfl
      simp only [hdsF, Bool.false_eq_true, ↓reduceIte, sep_emp, Nat.add_zero] at hm'
      have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) (w2n' ++ tailRem) ⋆ Rtail) m' := by
        rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws, hCertSplit,
            array64_append (workPtr + 400#64) w2n' tailRem, hw2']
        exact sep_cast hm' (by ac_rfl)
      exact hBackAll hdr out' s4' a2' (w2n' ++ tailRem) m' hh hs4' ha2'
        (by simp [hw2', tailRem, hdsF, after2n]; omega) h1
    · have hdsT : doScr = true := by dsimp only [doScr, flags]; rw [hfl3]; rfl
      have hfitT := hfitScrAll hdsT
      obtain ⟨hv1', hv2', hcn'⟩ := hC' hdsT
      simp only [hdsT, ↓reduceIte] at hm'
      have hscW : scrWords = bwenAlign8 ps1.p.toNat / 8 := by simp [scrWords, hdsT]
      obtain ⟨scrW', hscrW'L, hscrW'B⟩ :=
        LeanQbe.T.Examples.GrindCheckers.Common.exists_words64 (bwenAlign8 ps1.p.toNat / 8)
          (bytesOf (t := i8) scr')
          (by
            rw [EntryWorkerReduce.bytesOf_i8_length, hsc']
            simp [scrBs0, hdsT, hscW, bytes64_length_ds]; omega)
      let tail' := w2n' ++ vlo' ++ vhi' ++ cn' ++ scrW' ++ tailRem
      have htail'L : tail'.length = wws.length - 50 := by
        simp only [after2n, List.length_drop] at hfitT
        simp [tail', hw2', hv1', hv2', hcn', hscrW'L, tailRem, hdsT, hscW, after2n]; omega
      have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' := by
        have hscLen : scr'.length ≤ 2 ^ 64 := by
          rw [hsc']; simp [scrBs0, hdsT, hscW, bytes64_length_ds, bwenAlign8]; omega
        rw [array_i8_eq_bytes _ scr' hscLen, ← hscrW'B,
            ← array64_eq_bytes _ scrW' (by rw [hscrW'L]; unfold bwenAlign8; omega)] at hm'
        rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws, hCertSplit]
        dsimp only [tail']
        repeat rw [array64_append]
        have ha0 : workPtr + 400#64 + BitVec.ofNat 64 (8 * w2n'.length) = workPtr + coff := by
          rw [hw2', bv64_ofNat8_mul_const 2 ps1.n, BitVec.add_assoc]
        have ha1 : workPtr + coff + BitVec.ofNat 64 (8 * vlo'.length) = workPtr + coff +
          ps1.p * 8#64 := by
          rw [hv1']; exact bv64_add_p8 _ ps1.p
        have ha2 : workPtr + coff + ps1.p * 8#64 + BitVec.ofNat 64 (8 * vhi'.length) =
            workPtr + coff + 2#64 * ps1.p * 8#64 := by
          rw [hv2']; exact bv64_add_2p8 _ ps1.p
        have ha3 : workPtr + coff + 2#64 * ps1.p * 8#64 + BitVec.ofNat 64 (8 * cn'.length) =
            workPtr + coff + 3#64 * ps1.p * 8#64 := by
          rw [hcn']; exact bv64_add_3p8 _ ps1.p
        have ha4 : workPtr + coff + 3#64 * ps1.p * 8#64 + BitVec.ofNat 64 (8 * scrW'.length) =
            workPtr + 400#64 +
              BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
                (3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8))) := by
          rw [hscrW'L, bv64_add_ofNat8_add, bv64_add_ofNat8_add, bv64_ofNat8_mul_const 2 ps1.n,
            bv64_ofNat8_mul_const 3 ps1.p]; dsimp only [coff]; simp only [BitVec.add_assoc]
        have hs1 : workPtr + 400#64 + BitVec.ofNat 64 (8 * (w2n'.length + vlo'.length)) =
            workPtr + coff + ps1.p * 8#64 := by
          rw [bv64_add_ofNat8_add, ha0, ha1]
        have hs2 : workPtr + 400#64 +
          BitVec.ofNat 64 (8 * (w2n'.length + vlo'.length + vhi'.length)) =
            workPtr + coff + 2#64 * ps1.p * 8#64 := by
          rw [bv64_add_ofNat8_add, hs1, ha2]
        have hs3 : workPtr + 400#64 +
          BitVec.ofNat 64 (8 * (w2n'.length + vlo'.length + vhi'.length + cn'.length)) =
            workPtr + coff + 3#64 * ps1.p * 8#64 := by
          rw [bv64_add_ofNat8_add, hs2, ha3]
        have hs4 : workPtr + 400#64 +
          BitVec.ofNat 64 (8 * (w2n'.length + vlo'.length + vhi'.length + cn'.length +
            scrW'.length)) =
            workPtr + 400#64 +
              BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
                (3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8))) := by
          rw [bv64_add_ofNat8_add, hs3, ha4]
        simp only [List.length_append, ha0, hs1, hs2, hs3, hs4]
        exact sep_cast hm' (by ac_rfl)
      exact hBackAll hdr out' s4' a2' tail' m' hh hs4' ha2' htail'L h1
  refine wp_join_group (ts := [i64])
    (fun (scrBuf, ()) m4 =>
      (doScr = true → scrBuf = workPtr + coff + 3#64 * ps1.p * 8#64) ∧
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
        array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outA ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) w2nWs ⋆
        (if doScr then
          array64 (workPtr + coff) cacheVlo0 ⋆
          array64 (workPtr + coff + ps1.p * 8#64) cacheVhi0 ⋆
          array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
          array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0
         else emp) ⋆
        array64 (workPtr + 400#64 +
          BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
            (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
        Rtail) m4)
    (fun _ (scrBuf, ()) m4 ⟨hscrBufEq, hm4A⟩ => ?_)
    (fun _ _ => ?_)
  · have hCore := ds_single_core_wp (X := X) (doScr := doScr) (outA := outA)
      (cacheVlo0 := cacheVlo0) (cacheVhi0 := cacheVhi0) (cacheCn0 := cacheCn0) (scrBs0 := scrBs0)
      hAddHi hSubLo hSetup hBwenSlice hGrpEval
      hDualFit hPrimalFit hFinalize hScreen hpwsB hcwsB hLay hMeta
      rfl rfl rfl htolF htolNN hflags13 hcwsEq rfl hbetaL hthetaL hw2nL hs4L0 ha2L0
      (fun h => by have := hfitScrAll h; simp [cacheVlo0, h]; omega)
      (fun h => by have := hfitScrAll h; simp [cacheVhi0, h]; omega)
      (fun h => by have := hfitScrAll h; simp [cacheCn0, h]; omega)
      (fun h => by
        have hfit := hfitScrAll h
        have hscW : scrWords = bwenAlign8 ps1.p.toNat / 8 := by simp [scrWords, h]
        simp [scrBs0, h, hscW, bytes64_length_ds]; unfold bwenAlign8 at hfit ⊢; omega)
      hscrBufEq
      (by dsimp only [outA]; split <;> exact hpS4_0)
      (by dsimp only [outA]; split <;> exact hpA2_0)
      (by dsimp only [outA]; split <;> exact hpScr_0)
      ⟨fun h => by simp [outA, h, coff], fun h => by simp [outA, h, hpCV1_0]⟩
      hRet0 hRejoin hQ hm4A
    fsplit_wp hCore
  · rcases hflags13 with hfl1 | hfl3
    · have hdsF : doScr = false := by dsimp only [doScr, flags]; rw [hfl1]; rfl
      rw [hfl1]; sym => fsteps_nogrp; tactic =>
        refine ⟨fun h => by simp [hdsF] at h, ?_⟩
        simp only [hdsF, Bool.false_eq_true, ↓reduceIte, outA, tailRem, sep_emp, Nat.add_zero]
        have h1 := hm3bFull
        rw [hCertSplit, array64_split_at (workPtr + 400#64) tailW (2 * ps1.n.toNat) hw2nFit] at h1
        exact sep_cast h1 (by dsimp only [w2nWs, after2n]; ac_rfl)
    · have hdsT : doScr = true := by dsimp only [doScr, flags]; rw [hfl3]; rfl
      obtain ⟨Rscr, hRscr, hmScr⟩ :
          ∃ Rscr : Mem 64 → Prop,
            Rscr = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
                ps1.p] ⋆
              array64 (workPtr + 168#64) [outInit.D_lo, outInit.P_hi, outInit.gap_hi,
                outInit.rad_hi] ⋆
              array64 (workPtr + 200#64) [outInit.tmp_lo, outInit.tmp_hi, outInit.inv_1mc_hi,
                outInit.ct_hi,
                outInit.eta_n, outInit.partial_conj_hi, outInit.partial_reg_hi] ⋆
              array64 (workPtr + 312#64) [outInit.certified, outInit.screenedCount,
                outInit.errCode] ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
            (array64 (workPtr + 256#64) [outInit.pS4, outInit.pA2_4, outInit.pCacheVlo,
              outInit.pCacheVhi,
              outInit.pCacheCn, outInit.pScreenOut, outInit.screenBase] ⋆ Rscr) m3b := by
        refine ⟨_, rfl, ?_⟩
        have h1 := hm3bFull
        rw [dsOutMem_split4] at h1
        have ha1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
        have ha2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
        have ha3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
        rw [ha1, ha2, ha3] at h1; exact sep_cast h1 (by ac_rfl)
      clear hm3bFull
      have hLiftScr : ∀ m' : Mem 64,
          (array64 (workPtr + 256#64) [outInit.pS4, outInit.pA2_4,
            workPtr + coff, workPtr + coff + ps1.p * 8#64, workPtr + coff + 2#64 * ps1.p * 8#64,
            outInit.pScreenOut, outInit.screenBase] ⋆ Rscr) m' →
          (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
            array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
            array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
              ps1.p] ⋆
            BwenDsOutMem (workPtr + 168#64) outA ⋆
            array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
            array64 (workPtr + 400#64) w2nWs ⋆
            (if doScr then
              array64 (workPtr + coff) cacheVlo0 ⋆
              array64 (workPtr + coff + ps1.p * 8#64) cacheVhi0 ⋆
              array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
              array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0
             else emp) ⋆
            array64 (workPtr + 400#64 +
              BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
                (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
            Rtail) m' := fun m' hPost => by
        rw [hRscr] at hPost
        have hBackOut : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
            array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
              ps1.p] ⋆
            BwenDsOutMem (workPtr + 168#64) outA ⋆
            array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
            array64 (workPtr + 400#64) tailW ⋆ Rtail) m' := by
          rw [dsOutMem_split4]
          have ha1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
          have ha2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
          have ha3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
          rw [ha1, ha2, ha3]
          simp only [outA, hdsT, ↓reduceIte]
          exact sep_cast hPost (by ac_rfl)
        have hfitScr := hfitScrAll hdsT
        have hscW : scrWords = bwenAlign8 ps1.p.toNat / 8 := by simp [scrWords, hdsT]
        simp only [hdsT, ↓reduceIte, cacheVlo0, cacheVhi0, cacheCn0, scrBs0, tailRem, hscW]
        rw [hCertSplit, array64_split_at (workPtr + 400#64) tailW (2 * ps1.n.toNat) hw2nFit,
          array64_split_at _ after2n ps1.p.toNat (by omega),
          array64_split_at _ (after2n.drop ps1.p.toNat) ps1.p.toNat (by simp; omega),
          array64_split_at _ ((after2n.drop ps1.p.toNat).drop ps1.p.toNat) ps1.p.toNat
            (by simp; omega),
          array64_split_at _ (((after2n.drop ps1.p.toNat).drop ps1.p.toNat).drop ps1.p.toNat)
            (bwenAlign8 ps1.p.toNat / 8) (by simp; omega)] at hBackOut
        simp only [List.drop_drop,
          show ps1.p.toNat + ps1.p.toNat = 2 * ps1.p.toNat by omega,
          show 2 * ps1.p.toNat + ps1.p.toNat = 3 * ps1.p.toNat by omega,
          show workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat)) = workPtr + coff by
            rw [bv64_ofNat8_mul_const 2 ps1.n, BitVec.add_assoc],
          bv64_add_p8 (workPtr + coff) ps1.p,
          bv64_add_2p8 (workPtr + coff) ps1.p,
          bv64_add_3p8 (workPtr + coff) ps1.p,
          show workPtr + coff + 3#64 * ps1.p * 8#64 +
            BitVec.ofNat 64 (8 * (bwenAlign8 ps1.p.toNat / 8)) =
            workPtr + 400#64 +
              BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
                (3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8))) by
            rw [bv64_add_ofNat8_add, bv64_add_ofNat8_add, bv64_ofNat8_mul_const 2 ps1.n,
              bv64_ofNat8_mul_const 3 ps1.p]; dsimp only [coff]
            simp only [BitVec.add_assoc]] at hBackOut
        rw [array64_eq_bytes (workPtr + coff +
          3#64 * ps1.p * 8#64) _ (by simp; unfold bwenAlign8; omega),
            bytes_eq_array_i8 (workPtr + coff + 3#64 * ps1.p * 8#64) _
              (by rw [bytes64_length_ds]; simp; unfold bwenAlign8; omega)] at hBackOut
        exact sep_cast hBackOut (by dsimp only [w2nWs]; ac_rfl)
      rw [hfl3]; sym => fsteps_nogrp; tactic =>
        refine ⟨fun _ => by
          dsimp only [coff]; rw [← BitVec.add_assoc, BitVec.add_assoc workPtr]; rfl, hLiftScr _ ?_⟩
        dsimp only [coff]; framecalc

private theorem ds_single_post_meta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec)
    (hclen : clen.toNat = cb.length) (hwlen : wlen.toNat = wb.length)
    (hwwsL : 8 * wws.length = wb.length) (_hwwsGe50 : 50 ≤ wws.length)
    (hcwsL : 8 * cws.length = cb.length) (hcwsB : bytes64 cws = cb)
    (h8cws : 8 * cws.length ≤ 2 ^ 64) (hcwsGe2 : 2 ≤ cws.length)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpS4_0 : outInit.pS4 = workPtr + 336#64) (hpA2_0 : outInit.pA2_4 = workPtr + 368#64)
    (hpCV1_0 : outInit.pCacheVlo = 0#64) (_hpCV2_0 : outInit.pCacheVhi = 0#64)
    (_hpCN_0 : outInit.pCacheCn = 0#64) (hpScr_0 : outInit.pScreenOut = 0#64)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        (bytes certPtr cb ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
           0#64] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3) :
    wp Γ Q X (dsSinglePostMetaSub certPtr clen workPtr wlen 400#64 (workPtr + 64#64) (workPtr +
      168#64)) m3 := by
  unfold dsSinglePostMetaSub
  have hn1 := hMeta.1; have hnM := hMeta.2.1
  have hp1 := hMeta.2.2.1; have hpM := hMeta.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hRet0Cert : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      Q (0#64, ()) m' := fun hdr out' s4' a2' tail' m' hh hs ha ht hm' => by
    have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' := by
      rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws]; exact hm'
    obtain ⟨wb', hl', _, hm''⟩ := hBackAll hdr out' s4' a2' tail' m' hh hs ha ht h1
    exact hRet0 wb' m' hl' hm''
  obtain ⟨Rnp, hRnp, hmNp⟩ :
      ∃ Rnp : Mem 64 → Prop,
        Rnp = (array64 ps1.pX pbuf.xWs ⋆ array64 ps1.pY pbuf.yWs ⋆
          array64 ps1.pLamPos pbuf.lpWs ⋆ array64 ps1.pLamNeg pbuf.lnWs ⋆
          array64 ps1.pRho pbuf.rhoWs ⋆ array64 ps1.pLo pbuf.loWs ⋆ array64 ps1.pHi pbuf.hiWs ⋆
          (if ps1.nGroups = 0#64 then emp
           else array (t := i32) ps1.pGroupPtr pbuf.gPtrWs ⋆
                array (t := i32) ps1.pGroupKind pbuf.gKindWs ⋆
                array64 ps1.pGroupW pbuf.gWws) ⋆
          array64 certPtr cws ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
        (array64 (workPtr + 64#64) [ps1.n, ps1.p, ps1.nGroups, ps1.pX, ps1.pY,
            ps1.pLamPos, ps1.pLamNeg, ps1.pRho, ps1.pLo, ps1.pHi, ps1.pGroupPtr,
            ps1.pGroupKind, ps1.pGroupW] ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
           0#64] ⋆
         Rnp) m3 := by
    refine ⟨_, rfl, ?_⟩
    rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws] at hm3Prob
    unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm3Prob
    exact sep_cast hm3Prob (by ac_rfl)
  clear hm3Prob
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_step_grp0
        (array64 (workPtr + 64#64) [ps1.n, ps1.p, ps1.nGroups, ps1.pX, ps1.pY,
            ps1.pLamPos, ps1.pLamNeg, ps1.pRho, ps1.pLo, ps1.pHi, ps1.pGroupPtr,
            ps1.pGroupKind, ps1.pGroupW] ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
           0#64] ⋆ Rnp)
        (fun _ _ => by sym => fsteps_nogrp; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m3a hm3a => ?_
      clear hmNp
      sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0
        (array64 (workPtr + 64#64) [ps1.n, ps1.p, ps1.nGroups, ps1.pX, ps1.pY,
            ps1.pLamPos, ps1.pLamNeg, ps1.pRho, ps1.pLo, ps1.pHi, ps1.pGroupPtr,
            ps1.pGroupKind, ps1.pGroupW] ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
           ps1.p] ⋆ Rnp)
        (fun _ _ => by sym => fsteps_nogrp; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m3b hm3b => ?_
      clear hm3a
      have h3bFull : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p] ⋆
          BwenDsOutMem (workPtr + 168#64) outInit ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b := fun () => by
        rw [hRnp] at hm3b; unfold ProbMem BwenProbMem BwenProbStruct.toWords
        exact sep_cast hm3b (by ac_rfl)
      let tolBits := cws.getD 0 0#64
      let flags := cws.getD 1 0#64
      let certHdr := [tolBits, flags]
      have hCertHdrSplit : array64 certPtr cws =
          (array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) (cws.drop 2)) := by
        rw [array64_split_at certPtr cws 2 hcwsGe2]
        have htk2 : cws.take 2 = certHdr := by
          dsimp only [certHdr, tolBits, flags]
          match cws, hcwsGe2 with | _ :: _ :: _, _ => rfl
        rw [htk2, show certPtr + BitVec.ofNat 64 (8 * 2) = certPtr + 16#64 from rfl]
      obtain ⟨Rhdr, hRhdr, hmHdr⟩ :
          ∃ Rhdr : Mem 64 → Prop,
            Rhdr = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
              array64 (certPtr + 16#64) (cws.drop 2) ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
                ps1.p] ⋆
              BwenDsOutMem (workPtr + 168#64) outInit ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
            (array64 certPtr [tolBits, flags] ⋆ Rhdr) m3b := by
        refine ⟨_, rfl, ?_⟩
        have hf := h3bFull ()
        rw [hCertHdrSplit] at hf
        exact sep_cast hf (by dsimp only [certHdr]; ac_rfl)
      clear hm3b
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_step_grp0 (fun mF => mF = m3b) (fun Jbp hJbp => ?_) (fun _ mF hmF => ?_)
          rotate_left
          · subst mF
            obtain ⟨Rbp, hRbp, hmBp⟩ :
                ∃ Rbp : Mem 64 → Prop,
                  Rbp = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
                    BwenDsOutMem (workPtr + 168#64) outInit ⋆
                    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                    array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                  (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                    ps1.n, ps1.p] ⋆ Rbp) m3b :=
              ⟨_, rfl, sep_cast (h3bFull ()) (by ac_rfl)⟩
            clear hmHdr
            sym => fsteps; tactic =>
              rw [hRbp] at *
              refine hRet0Cert [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64,
                ps1.n, ps1.p]
                outInit s4_0 a2_0 tailW _ rfl hs4L0 ha2L0 htailL ?_
              dsimp only [ivNInfBits, ivPInfBits, bwenErrBadProb, bwenErrBadBuf] at *; framecalc
          sym =>
            fsteps_nogrp
            all_goals ftactic => try exact rfl
            all_goals ftactic =>
              try exact hRet0Cert [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                ps1.n, ps1.p] outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
            ftactic =>
              have htolF : f64IsFinite tolBits = true :=
                (f64IsFinite_iff_expMask tolBits).mpr (by assumption)
              have htolNN : 0 ≤ f64ValRat tolBits := (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
              have hflags13 : flags = 1#64 ∨ flags = 3#64 := by
                have h1 : (flags &&& 1#64) ≠ 0#64 := by assumption
                have h2 : (flags &&& ~~~(3#64)) = 0#64 := by assumption
                have hxEq : flags = (flags &&& 3#64) := by
                  apply BitVec.eq_of_getElem_eq; intro i h64
                  have hi := congrArg (fun v : BitVec 64 => v[i]) h2
                  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi ⊢
                  cases h3 : (3#64)[i] <;> simp_all
                have hle3 : flags.toNat ≤ 3 := by
                  rw [hxEq, BitVec.toNat_and]
                  exact Nat.le_trans Nat.and_le_right (by decide)
                have hne0 : flags.toNat ≠ 0 := fun h => h1 (by
                  have : flags = 0#64 := BitVec.eq_of_toNat_eq h; rw [this]; rfl)
                have hne2 : flags.toNat ≠ 2 := fun h => h1 (by
                  have : flags = 2#64 := BitVec.eq_of_toNat_eq h; rw [this]; rfl)
                rcases (show flags.toNat = 1 ∨ flags.toNat = 3 by omega) with hf1 | hf3
                · exact Or.inl (BitVec.eq_of_toNat_eq hf1)
                · exact Or.inr (BitVec.eq_of_toNat_eq hf3)
              have hcwsEq : cws.length = 2 + ps1.p.toNat + ps1.n.toNat := by
                have hEq : clen = 16#64 + (ps1.p + ps1.n) * 8#64 := by assumption
                have h1 := congrArg BitVec.toNat hEq
                have hpn := bv64_add_toNat ps1.p ps1.n (by omega)
                have h8 : (8#64).toNat = 8 := rfl
                have h16 : (16#64).toNat = 16 := rfl
                simp only [BitVec.toNat_add, BitVec.toNat_mul, hpn, h8, h16] at h1
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
              let doScr : Bool := (flags &&& 2#64) != 0#64
              clear hmHdr
              let reqSzVal : BitVec 64 :=
                if doScr then 400#64 + 2#64 * ps1.n * 8#64 + 3#64 * ps1.p * 8#64 +
                  ((ps1.p + 7#64) &&& ~~~7#64)
                else 400#64 + 2#64 * ps1.n * 8#64
              have hreqSzToNat : reqSzVal.toNat = 400 + 2 * ps1.n.toNat * 8 +
                  (if doScr then 3 * ps1.p.toNat * 8 + bwenAlign8 ps1.p.toNat else 0) := by
                cases hdo : doScr
                · simp only [reqSzVal, hdo, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                  have h400 : (400#64).toNat = 400 := rfl
                  have h2 : (2#64).toNat = 2 := rfl
                  have h8 : (8#64).toNat = 8 := rfl
                  simp only [BitVec.toNat_add, BitVec.toNat_mul, h400, h2, h8]
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]
                · simp only [reqSzVal, hdo, ↓reduceIte, bwenAlign8]
                  have hal : ((ps1.p + 7#64) &&& ~~~7#64).toNat = ((ps1.p.toNat + 7) / 8) * 8 := by
                    have hsum : (ps1.p + 7#64).toNat = ps1.p.toNat + 7 :=
                      bv64_add_toNat ps1.p 7#64 (by rw [show (7#64).toNat = 7 from rfl]; omega)
                    have hsh : ((ps1.p + 7#64) &&& ~~~7#64) = ((ps1.p + 7#64) >>> 3) <<< 3 := by
                      apply BitVec.eq_of_getElem_eq; intro i h64
                      simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
                        BitVec.getElem_ushiftRight]
                      by_cases h3 : i < 3
                      · have ht : (7#64)[i] = true := by
                          rw [BitVec.getElem_eq_testBit_toNat, show (7#64).toNat = 7 from rfl]
                          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
                        simp [ht, h3]
                      · have hf : (7#64)[i] = false := by
                          rw [BitVec.getElem_eq_testBit_toNat, show (7#64).toNat = 7 from rfl]
                          exact Nat.testBit_lt_two_pow (by
                            have : 8 ≤ 2 ^ i := Nat.le_trans (by decide : 8 ≤ 2 ^ 3)
                              (Nat.pow_le_pow_right (by omega) (by omega))
                            omega)
                        simp [hf, h3]
                        rw [show 3 + (i - 3) = i by omega]; rfl
                    rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsum]
                    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
                    rw [Nat.mod_eq_of_lt (by omega)]
                  have h400 : (400#64).toNat = 400 := rfl
                  have h2 : (2#64).toNat = 2 := rfl
                  have h3 : (3#64).toNat = 3 := rfl
                  have h8 : (8#64).toNat = 8 := rfl
                  simp only [BitVec.toNat_add, BitVec.toNat_mul, h400, h2, h3, h8, hal]
                  have hm1 : (2 * ps1.n.toNat) % 2 ^ 64 = 2 * ps1.n.toNat :=
                    Nat.mod_eq_of_lt (by omega)
                  have hm2 : (2 * ps1.n.toNat * 8) % 2 ^ 64 = 2 * ps1.n.toNat * 8 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hm3 : (400 + 2 * ps1.n.toNat * 8) % 2 ^ 64 = 400 + 2 * ps1.n.toNat * 8 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hm4 : (3 * ps1.p.toNat) % 2 ^ 64 = 3 * ps1.p.toNat :=
                    Nat.mod_eq_of_lt (by omega)
                  have hm5 : (3 * ps1.p.toNat * 8) % 2 ^ 64 = 3 * ps1.p.toNat * 8 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hm6 : (400 + 2 * ps1.n.toNat * 8 + 3 * ps1.p.toNat * 8) % 2 ^ 64 =
                      400 + 2 * ps1.n.toNat * 8 + 3 * ps1.p.toNat * 8 := Nat.mod_eq_of_lt (by omega)
                  have hm7 : (400 + 2 * ps1.n.toNat * 8 + 3 * ps1.p.toNat * 8 +
                    (ps1.p.toNat + 7) / 8 * 8) % 2 ^ 64 =
                      400 + 2 * ps1.n.toNat * 8 + 3 * ps1.p.toNat * 8 + (ps1.p.toNat + 7) / 8 * 8 :=
                        Nat.mod_eq_of_lt (by omega)
                  rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7]; omega
              refine wp_step_val reqSzVal (fun _ _ => ?_) (fun _ => ?_)
              · rcases hflags13 with hfl1 | hfl3
                · have hdsF : doScr = false := by simp [doScr, hfl1]
                  rw [hfl1]; sym => fsteps_nogrp; tactic => exact ⟨rfl, by simp [reqSzVal, hdsF]⟩
                · have hdsT : doScr = true := by simp [doScr, hfl3]
                  rw [hfl3]; sym => fsteps_nogrp; tactic =>
                    exact ⟨rfl, by simp only [reqSzVal, hdsT, ↓reduceIte]; rfl⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hRet0Cert [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                      ps1.n, ps1.p]
                      outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
                · ftactic =>
                    have hwReq : reqSzVal.toNat ≤ wlen.toNat := by bv_omega
                    rw [hreqSzToNat] at hwReq
                    fsplit_wp (ds_single_setup_scr_wp hAddHi hSubLo hSetup hBwenSlice hGrpEval
                      hDualFit hPrimalFit hFinalize hScreen hwlen hwwsL hcwsB h8cws
                      hs4L0 ha2L0 htailL hpS4_0 hpA2_0 hpCV1_0 hpScr_0 hpwsB hLay hMeta
                      htolF htolNN hflags13 hcwsEq hwReq hRet0 hBackAll hQ (h3bFull ()))

public theorem bwen_dual_shard_check_single_bytes_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hParse : Γ.Has "bwen_ds_parse_prob_bytes" bwenParseProbBytesSpec)
    (hValMeta : Γ.Has "bwen_ds_validate_meta" bwenDsValidateMetaSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec) :
    ∀ xs m Q X, bwenDualShardCheckSingleBytesSpec xs m Q X →
      Func.wp Γ bwen_dual_shard_check_single_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, certPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hplen, hclen, hwlen, hpb60, hcb60, hwb60, hQ⟩
  refine func_wp_eq (dsSingleSplit_eq probPtr plen certPtr clen workPtr wlen) ?_
  refine ds_single_entry_slice_wp hm hclen hwlen hcb60 hwb60 hQ ?_
  intro cws wws ps0 out0 s4_0 a2_0 tailW m8 hwwsL hwwsGe50 hcwsL hcwsB h8cws hcwsGe2
    hs4L0 ha2L0 htailL hm8Fixed
  refine ds_single_out_init_wp hm8Fixed ?_
  intro m2 hm2Out
  unfold dsSinglePostParseSub
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
    certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk }
  have hpS4_0 : outInit.pS4 = workPtr + 336#64 := rfl
  have hpA2_0 : outInit.pA2_4 = workPtr + 368#64 := rfl
  have hpCV1_0 : outInit.pCacheVlo = 0#64 := rfl
  have hpCV2_0 : outInit.pCacheVhi = 0#64 := rfl
  have hpCN_0 : outInit.pCacheCn = 0#64 := rfl
  have hpScr_0 : outInit.pScreenOut = 0#64 := rfl
  have hmParse : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps0 ⋆
      (bytes certPtr cb ⋆
       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ R)) m2 := sep_cast hm2Out (by ac_rfl)
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  have hJoinFixed : ∀ (hdr : List (BitVec 64)) (ps' : BwenProbStruct) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 workPtr hdr ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
        BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr ps' out' s4' a2' tail' m' hh hs ha ht hm'
    let wws' := hdr ++ ps'.toWords ++ out'.toWords ++ s4' ++ a2' ++ tail'
    have hlen' : wws'.length = wws.length := by
      simp [wws', hh, hs, ha, ht, BwenProbStruct.toWords, BwenDsOutStruct.toWords]; omega
    refine ⟨bytes64 wws', by rw [bytes64_length_ds, hlen']; omega, ?_, ?_⟩
    · have hba : ∀ a b : List (BitVec 64), bytes64 (a ++ b) = bytes64 a ++ bytes64 b := fun a b =>
        by
        unfold bytes64; exact List.flatMap_append
      have htk : wws'.take 8 = hdr := by
        simp only [wws', List.append_assoc,
          List.take_append_of_le_length (by omega : 8 ≤ hdr.length),
          List.take_of_length_le (by omega : hdr.length ≤ 8)]
      rw [← List.take_append_drop 8 wws', hba,
        List.take_append_of_le_length (by rw [bytes64_length_ds, List.length_take]; omega),
        htk, List.take_of_length_le (by rw [bytes64_length_ds, hh]; decide)]
    · rw [← array64_eq_bytes workPtr wws' (by omega)]
      have hj := work_ds_fixed_join workPtr hdr s4' a2' tail' ps' out' hh hs ha
      rw [← hj]; exact sep_cast hm' (by ac_rfl)
  have hJoinRet0 : ∀ (hdr : List (BitVec 64)) (ps' : BwenProbStruct) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 workPtr hdr ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
        BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' →
      Q (0#64, ()) m' := fun hdr ps' out' s4' a2' tail' m' hh hs ha ht hm' => by
    obtain ⟨wb', hlen', _, hm''⟩ := hJoinFixed hdr ps' out' s4' a2' tail' m' hh hs ha ht hm'
    exact hRet0 wb' m' hlen' hm''
  refine wp_step_grp0
    (fun mF => ∃ psF : BwenProbStruct,
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
          0#64] ⋆
        BwenProbMem (workPtr + 64#64) psF ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ R) mF)
    (fun Jbad hJbad => ?_)
    (fun _ mF ⟨psF, hmF⟩ => by
      obtain ⟨Rbad, hRbad, hmBad⟩ :
          ∃ Rbad : Mem 64 → Prop,
            Rbad = (bytes probPtr pb ⋆ bytes certPtr cb ⋆ BwenProbMem (workPtr + 64#64) psF ⋆
              BwenDsOutMem (workPtr + 168#64) outInit ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ R) ∧
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
              0#64] ⋆ Rbad) mF :=
        ⟨_, rfl, sep_cast hmF (by ac_rfl)⟩
      clear hmF
      sym => fsteps; tactic =>
        rw [hRbad] at *
        refine hJoinRet0
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64, 0#64, 0#64]
          psF outInit s4_0 a2_0 tailW _ rfl hs4L0 ha2L0 htailL ?_
        dsimp only [ivNInfBits, ivPInfBits, bwenErrBadProb, bwenErrBadBuf] at *; framecalc)
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) m2 _ X ⟨pb, ps0, _, hmParse, hplen, hpb60,
      fun okP ps1 m3 hm3 _ hokP => ?_⟩)
  cases okP
  · sym => fsteps_nogrp; tactic => exact ⟨ps1, sep_cast hm3 (by ac_rfl)⟩
  obtain ⟨_, _, pws, pbuf, _, hpwsB, hLay, _, _⟩ := hokP rfl
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn1_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLay
  have hBufLens := ds_parsedProbLayout_buf_lens hLay
  let Rtail : Mem 64 → Prop := Rtail0 ⋆ R
  have hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
      (bytes certPtr cb ⋆
       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3 := by
    have h1 : ((bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ emp) ⋆
        (bytes certPtr cb ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
           0#64] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ R)) m3 := by
      rw [hpwsB, sep_emp]; exact sep_cast hm3 (by ac_rfl)
    exact sep_cast (sep_mono hToProb0 h1) (by dsimp only [Rtail]; ac_rfl)
  have hFromProb : ∀ (F : Mem 64 → Prop) (m' : Mem 64),
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0 ⋆ F) m' →
      (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ F) m' := fun F m' hm' => by
    have h0 : ((ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0) ⋆ F) m' := sep_cast hm' (by ac_rfl)
    have h1 := sep_mono hFromProb0 h0
    rw [hpwsB, sep_emp] at h1; exact sep_cast h1 (by ac_rfl)
  have hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' s4' a2' tail' m' hh hs ha ht hm'
    have h1 :=
      hFromProb (bytes certPtr cb ⋆ array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' (sep_cast hm' (by dsimp only [Rtail]; ac_rfl))
    exact hJoinFixed hdr ps1 out' s4' a2' tail' m' hh hs ha ht (sep_cast h1 (by ac_rfl))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
        (hValMeta (workPtr + 64#64, ()) m3 _ X ⟨fun h => absurd h (by bv_omega), fun _ =>
          ⟨ps1, pbuf, _, hm3Prob, fun _ _ => hBufLens, fun okM hokM => ?_⟩⟩)
      cases okM
      · sym => fsteps_nogrp; tactic =>
          have h1 := hFromProb (bytes certPtr cb ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
                0#64] ⋆
              BwenDsOutMem (workPtr + 168#64) outInit ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆
                R) m3 (sep_cast hm3Prob (by dsimp only [Rtail]; ac_rfl))
          exact ⟨ps1, sep_cast h1 (by ac_rfl)⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          fsplit_wp (ds_single_post_meta_wp hAddHi hSubLo hSetup hBwenSlice hGrpEval
            hDualFit hPrimalFit hFinalize hScreen
            hclen hwlen hwwsL hwwsGe50 hcwsL hcwsB h8cws hcwsGe2 hs4L0 ha2L0 htailL
            hpS4_0 hpA2_0 hpCV1_0 hpCV2_0 hpCN_0 hpScr_0
            hpwsB hLay (hokM rfl) hRet0 hBackAll hQ hm3Prob)

#assert_std3 bwen_dual_shard_check_single_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingle
