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
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.EntryReduce`: Partition Reducer Entrypoint WP Proof (`<= std3`)

Verifies `bwen_dual_shard_reduce_bytes` (`bwen_dual_shard.h`) with `0` `sorry` and `0`
`maxHeartbeats` overrides, establishing `BwenDsReduceWitness` directly for composition with
`Helpers.compose_workers_and_reduce`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryReduce

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem take8_eq_of_le (xs : List (BitVec 64)) (h : 8 ≤ xs.length) :
    xs.take 8 = [xs.getD 0 0#64, xs.getD 1 0#64, xs.getD 2 0#64, xs.getD 3 0#64,
                 xs.getD 4 0#64, xs.getD 5 0#64, xs.getD 6 0#64, xs.getD 7 0#64] := by
  match xs, h with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

private theorem getD_drop_take8 (rws : List (BitVec 64)) (off : Nat) (h : off + 8 ≤ rws.length) :
    (rws.drop off).take 8 =
      [rws.getD off 0#64, rws.getD (off + 1) 0#64, rws.getD (off + 2) 0#64, rws.getD (off + 3) 0#64,
       rws.getD (off + 4) 0#64, rws.getD (off + 5) 0#64, rws.getD (off + 6) 0#64,
         rws.getD (off + 7) 0#64] := by
  rw [take8_eq_of_le (rws.drop off) (by simp; omega)]
  have hg : ∀ k, (rws.drop off).getD k 0#64 = rws.getD (off + k) 0#64 := fun k => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [hg, Nat.add_zero]

private c0_subexpr_slice! dsReduceOutInitSlice1 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF] cut [k at [to_store 7, storeSkip]]

private c0_subexpr_slice! dsReduceOutInitSlice2 from bwen_dual_shard_reduce_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_store 7, storeSkip] cut [k at [to_group 1]]

private c0_subexpr_slice! dsReduceEntrySlice from bwen_dual_shard_reduce_bytes_body at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_jnz 5, jnzF]]

private c0_subexpr! dsReducePostParseSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group]

private c0_subexpr! dsReducePostMetaSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT]

private c0_subexpr! dsReduceModeSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF]

private c0_subexpr! dsReduceLoopSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! dsReduceTailSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! dsReduceEpilogueSub from bwen_dual_shard_reduce_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
   after_call "bwen_ds_finalize_gap"]

private theorem ds_reduce_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr totScr nBv pBv : BitVec 64} {okF : Bool} {out3 : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m7 : Mem 64}
    (hm : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv,
      pBv] ⋆
        BwenDsOutMem (workPtr + 168#64) out3 ⋆ R) m7)
    (hK : ∀ m' : Mem 64,
        (array64 workPtr [if okF then 1#64 else 0#64, out3.D_lo, out3.P_hi, out3.gap_hi,
          out3.errCode, totScr, nBv, pBv] ⋆
          BwenDsOutMem (workPtr + 168#64) { out3 with screenedCount := totScr } ⋆ R) m' →
        Q (if okF then 1#64 else 0#64, ()) m') :
    wp Γ Q X (dsReduceEpilogueSub workPtr (workPtr + 168#64) totScr okF) m7 := by
  unfold dsReduceEpilogueSub
  let rc : BitVec 64 := if okF then 1#64 else 0#64
  obtain ⟨Rw, hRw, hmW⟩ :
      ∃ Rw : Mem 64 → Prop,
        Rw = (array64 (workPtr + 200#64) [out3.tmp_lo, out3.tmp_hi, out3.inv_1mc_hi, out3.ct_hi,
          out3.eta_n, out3.partial_conj_hi, out3.partial_reg_hi] ⋆
          array64 (workPtr + 256#64) [out3.pS4, out3.pA2_4, out3.pCacheVlo, out3.pCacheVhi,
            out3.pCacheCn, out3.pScreenOut, out3.screenBase] ⋆ R) ∧
        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
         array64 (workPtr + 168#64) [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi] ⋆
         array64 (workPtr + 312#64) [out3.certified, out3.screenedCount, out3.errCode] ⋆
           Rw) m7 := by
    refine ⟨_, rfl, ?_⟩
    rw [dsOutMem_split4] at hm
    have ha1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
    have ha2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
    have ha3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
    rw [ha1, ha2, ha3] at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_bind_mem
        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
         array64 (workPtr + 168#64) [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi] ⋆
         array64 (workPtr + 312#64) [out3.certified, totScr, out3.errCode] ⋆ Rw)
        (by dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc) fun m0 hm0 => ?_
      clear hmW
      refine wp_step_val rc (fun _ _ => by
        cases okF <;> (sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)) fun _ => ?_
      sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0
        (array64 workPtr [rc, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
         array64 (workPtr + 168#64) [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi] ⋆
         array64 (workPtr + 312#64) [out3.certified, totScr, out3.errCode] ⋆ Rw)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m1 hm1 => ?_
      clear hm0; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0
        (array64 workPtr [rc, out3.D_lo, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
         array64 (workPtr + 168#64) [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi] ⋆
         array64 (workPtr + 312#64) [out3.certified, totScr, out3.errCode] ⋆ Rw)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m2 hm2 => ?_
      clear hm1; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0
        (array64 workPtr [rc, out3.D_lo, out3.P_hi, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
         array64 (workPtr + 168#64) [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi] ⋆
         array64 (workPtr + 312#64) [out3.certified, totScr, out3.errCode] ⋆ Rw)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m3 hm3 => ?_
      clear hm2; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0
        (array64 workPtr [rc, out3.D_lo, out3.P_hi, out3.gap_hi, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
         array64 (workPtr + 168#64) [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi] ⋆
         array64 (workPtr + 312#64) [out3.certified, totScr, out3.errCode] ⋆ Rw)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m4 hm4 => ?_
      clear hm3; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0
        (array64 workPtr [rc, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, 0#64, nBv, pBv] ⋆
         array64 (workPtr + 168#64) [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi] ⋆
         array64 (workPtr + 312#64) [out3.certified, totScr, out3.errCode] ⋆ Rw)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m5 hm5 => ?_
      clear hm4; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0
        (array64 workPtr [rc, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, nBv, pBv] ⋆
         array64 (workPtr + 168#64) [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi] ⋆
         array64 (workPtr + 312#64) [out3.certified, totScr, out3.errCode] ⋆ Rw)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m6 hm6 => ?_
      clear hm5
      have hmDone : (array64 workPtr [rc, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr,
        nBv, pBv] ⋆
          BwenDsOutMem (workPtr + 168#64) { out3 with screenedCount := totScr } ⋆ R) m6 := by
        rw [hRw] at hm6; rw [dsOutMem_split4]
        have ha1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
        have ha2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
        have ha3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
        rw [ha1, ha2, ha3]; exact sep_cast hm6 (by ac_rfl)
      cases okF
      · sym => fsteps; tactic => exact hmDone
      · sym => fsteps; tactic => exact hmDone

private theorem dsReduceSplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_dual_shard_reduce_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      dsReduceEntrySlice p0 p2 p3 p4 p5 (fun fixedSz =>
        dsReduceOutInitSlice1 p4 (fun probOut outOut =>
          dsReduceOutInitSlice2 outOut
            (dsReducePostParseSub p0 p1 p2 p3 p4 p5 fixedSz probOut outOut))) := rfl

private theorem ds_reduce_out_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
    wp Γ Q X (dsReduceOutInitSlice1 workPtr (fun probOut outOut =>
      dsReduceOutInitSlice2 outOut (k probOut outOut))) m8 := by
  unfold dsReduceOutInitSlice1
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

private theorem ds_reduce_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr rlen workPtr wlen : BitVec 64}
    {pb rb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb ⋆ R) mem)
    (hrlen : rlen.toNat = rb.length) (hwlen : wlen.toNat = wb.length)
    (hrb60 : rb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (hK : ∀ (rws wws : List (BitVec 64)) (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct)
        (s4_0 a2_0 tailW : List (BitVec 64)) (m8 : Mem 64),
        8 * wws.length = wb.length → 50 ≤ wws.length →
        8 * rws.length = rb.length → bytes64 rws = rb → 8 * rws.length ≤ 2 ^ 64 → 3 ≤ rws.length →
        s4_0.length = 4 → a2_0.length = 4 → tailW.length = wws.length - 50 →
        (BwenDsOutMem (workPtr + 168#64) out0 ⋆
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆
           array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
             0#64] ⋆
           BwenProbMem (workPtr + 64#64) ps0 ⋆
           array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
           array64 (workPtr + 400#64) tailW ⋆ R)) m8 →
        wp Γ Q X (k 400#64) m8) :
    wp Γ Q X (dsReduceEntrySlice probPtr redPtr rlen workPtr wlen k) mem := by
  unfold dsReduceEntrySlice
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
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
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆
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
        Rw8 = (bytes probPtr pb ⋆ bytes redPtr rb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) ∧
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
      by_cases hb0 : redPtr = 0#64
      · subst hb0; sym => fsteps_nogrp; tactic => exact hFailPre
      by_cases hbMin : rlen.toNat < 24
      · sym => fsteps_nogrp; tactic => exact hFailPre
      by_cases hbal : ((redPtr ||| rlen) &&& 7#64) ≠ 0#64
      · sym => fsteps_nogrp; tactic => exact hFailPre
      have hbal : ((redPtr ||| rlen) &&& 7#64) = 0#64 := Decidable.byContradiction hbal
      by_cases hw400 : wlen.toNat < 400
      · sym => fsteps_nogrp; tactic => exact hFailPre
      have hbMod8 : rb.length % 8 = 0 := by rw [← hrlen]; exact mod8_of_or_and7_ds redPtr rlen hbal
      obtain ⟨rws, hrwsL, hrwsB⟩ :=
        GrindCheckers.Common.exists_words64 (rb.length / 8) rb (by omega)
      have h8rws : 8 * rws.length ≤ 2 ^ 64 := by omega
      have hrwsGe3 : 3 ≤ rws.length := by omega
      have hwwsGe50 : 50 ≤ wws.length := by omega
      obtain ⟨ps0, out0, s4_0, a2_0, tailW, hs4L0, ha2L0, htailL, hmFixed⟩ :
          ∃ (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct) (s4_0 a2_0 tailW : List (BitVec 64)),
            s4_0.length = 4 ∧ a2_0.length = 4 ∧ tailW.length = wws.length - 50 ∧
            (bytes probPtr pb ⋆ bytes redPtr rb ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
                0#64] ⋆
              BwenProbMem (workPtr + 64#64) ps0 ⋆ BwenDsOutMem (workPtr + 168#64) out0 ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ R) m8 := by
        let wws1 : List (BitVec 64) :=
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ++ wws.drop 8
        have hwws1L : wws1.length = wws.length := by simp [wws1]; omega
        have hmArr : (bytes probPtr pb ⋆ bytes redPtr rb ⋆ array64 workPtr wws1 ⋆ R) m8 := by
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
          exact hK rws wws ps0 out0 s4_0 a2_0 tailW m8 (by omega) hwwsGe50
            (by omega) hrwsB h8rws hrwsGe3 hs4L0 ha2L0 htailL (sep_cast hmFixed (by ac_rfl))

private theorem ds_reduce_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr workPtr tolBits nShardsBv modeFlag omegaHi regHi totScr : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3b : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (_hwwsGe50 : 50 ≤ wws.length) (hrwsB : bytes64 rws = rb) (h8rws : 8 * rws.length ≤ 2 ^ 64)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = rws.getD 0 0#64) (hnsEq : nShardsBv = rws.getD 1 0#64)
    (hmdEq : modeFlag = rws.getD 2 0#64)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hmodeCases : modeFlag = 0#64 ∨ (modeFlag = 1#64 ∧ ps1.nGroups = 0#64))
    (hns1 : 1 ≤ nShardsBv.toNat)
    (hnsLe : nShardsBv.toNat ≤ (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1))
    (hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length)
    (hw2nFit : 2 * ps1.n.toNat ≤ tailW.length)
    (homF : f64IsFinite omegaHi = true) (hrgF : f64IsFinite regHi = true)
    (sp : ShardPartition (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1) nShardsBv.toNat)
    (hShAll : ∀ k : Fin nShardsBv.toNat,
      ∃ sh : ShardHdr,
        decodeShardHdr ((rws.drop (3 + 8 * k.val)).take 8) = some sh ∧
        sh.status = 1#64 ∧ sh.modeFlag = modeFlag ∧
        sh.sStart.toNat = sp.start k ∧ sh.sEnd.toNat = sp.stop k ∧
        f64IsFinite sh.conjHi = true ∧ f64IsFinite sh.regHi = true)
    (hSumOm : finSum (fun k : Fin nShardsBv.toNat =>
      f64ValRat (rws.getD (3 + 8 * k.val + 4) 0#64)) ≤ f64ValRat omegaHi)
    (hSumRg : finSum (fun k : Fin nShardsBv.toNat =>
      f64ValRat (rws.getD (3 + 8 * k.val + 5) 0#64)) ≤ f64ValRat regHi)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (hm3bFull : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b) :
    wp Γ Q X (dsReduceTailSub redPtr workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p
      (workPtr + 400#64) tolBits (nShardsBv * 64#64) omegaHi regHi totScr) m3b := by
  unfold dsReduceTailSub
  subst htolEq; subst hnsEq; subst hmdEq
  have hnM := hMeta.2.1; have hp1 := hMeta.2.2.1; have hpM := hMeta.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  let nShardsBv := rws.getD 1 0#64
  let modeFlag := rws.getD 2 0#64
  let tolBits := rws.getD 0 0#64
  let nShards := nShardsBv.toNat
  let betaOff := 3 + 8 * nShards
  let betaWs := (rws.drop betaOff).take ps1.p.toNat
  let thetaWs := (rws.drop (betaOff + ps1.p.toNat)).take ps1.n.toNat
  have hbetaOff' : 3 + 8 * nShards + ps1.p.toNat + ps1.n.toNat = rws.length := hbetaOff
  have hbetaL : betaWs.length = ps1.p.toNat := by simp [betaWs, betaOff]; omega
  have hthetaL : thetaWs.length = ps1.n.toNat := by simp [thetaWs, betaOff]; omega
  have htN_leP : (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1) ≤ ps1.p.toNat := by
    split
    · exact Nat.le_refl _
    · unfold psEffNg; have hngP := hMeta.2.2.2.2.1; split <;> omega
  have hnsLeP : nShards ≤ ps1.p.toNat := Nat.le_trans hnsLe htN_leP
  have hRedSplit : array64 redPtr rws =
      (array64 redPtr (rws.take betaOff) ⋆
       array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
       array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs) := by
    rw [array64_split_at redPtr rws betaOff (by dsimp only [betaOff]; omega),
        array64_split_at _ (rws.drop betaOff) ps1.p.toNat (by simp [betaOff]; omega)]
    have haddr1 : redPtr + BitVec.ofNat 64 (8 * betaOff) = redPtr + 24#64 + nShardsBv * 64#64 := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      have h24 : (24#64).toNat = 24 := rfl
      have h64 : (64#64).toNat = 64 := rfl
      have hnsN : nShardsBv.toNat = nShards := rfl
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, h24, h64, hnsN]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      dsimp only [betaOff]; omega
    have haddr2 : redPtr + 24#64 + nShardsBv * 64#64 + BitVec.ofNat 64 (8 * ps1.p.toNat) =
        redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64 :=
      (addr_mul8 _ ps1.p ps1.p.toNat rfl).symm
    have hthEq : (rws.drop betaOff).drop ps1.p.toNat = thetaWs := by
      rw [List.drop_drop]; dsimp only [thetaWs]
      rw [List.take_of_length_le (by simp [betaOff]; omega)]
    rw [haddr1, haddr2, hthEq]; ac_rfl
  let w2nWs := tailW.take (2 * ps1.n.toNat)
  let tailRest := tailW.drop (2 * ps1.n.toNat)
  have hw2nL : w2nWs.length = 2 * ps1.n.toNat := by simp [w2nWs]; omega
  have hm4Split : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
      array64 redPtr (rws.take betaOff) ⋆
      array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
      array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
        ps1.p] ⋆
      BwenDsOutMem (workPtr + 168#64) outInit ⋆
      array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
      array64 (workPtr + 400#64) w2nWs ⋆
      array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆
      Rtail) m3b := by
    have h1 := hm3bFull
    rw [hRedSplit, array64_split_at (workPtr + 400#64) tailW (2 * ps1.n.toNat) hw2nFit] at h1
    exact sep_cast h1 (by dsimp only [w2nWs, tailRest, betaWs, thetaWs]; ac_rfl)
  have hRejoinRed : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (w2n' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → w2n'.length = 2 * ps1.n.toNat →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr (rws.take betaOff) ⋆
        array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
        array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) w2n' ⋆
        array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆
        Rtail) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' w2n' m' hh hw2' hm'
    have ht' : (w2n' ++ tailRest).length = wws.length - 50 := by simp [hw2', tailRest]; omega
    have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) (w2n' ++ tailRest) ⋆ Rtail) m' := by
      rw [← hrwsB, ← array64_eq_bytes redPtr rws h8rws, hRedSplit,
          array64_append (workPtr + 400#64) w2n' tailRest, hw2']
      exact sep_cast hm' (by ac_rfl)
    exact hBackAll hdr out' s4_0 a2_0 (w2n' ++ tailRest) m' hh hs4L0 ha2L0 ht' h1
  clear hm3bFull
  let Rdf : Mem 64 → Prop :=
    array64 redPtr (rws.take betaOff) ⋆ array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆
    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
    array64 (workPtr + 400#64) w2nWs ⋆
    array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆ Rtail
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call
        (vs := (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64, workPtr +
          168#64, ())) rfl
        (hDualFit (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64, workPtr +
          168#64, ()) m3b _ X
          ⟨ps1, pbuf, thetaWs, outInit, Rdf, sep_cast hm4Split (by dsimp only [Rdf]; ac_rfl),
           hMeta, hthetaL, fun dualFitLo out1 m5 hme1 hm5 hDualFitOk => ?_⟩)
      have hm5Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr (rws.take betaOff) ⋆
          array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
          array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p] ⋆
          array64 (workPtr + 168#64) out1.toWords ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) w2nWs ⋆
          array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆
            Rtail) m5 := by
        unfold BwenDsOutMem at hm5; exact sep_cast hm5 (by dsimp only [Rdf]; ac_rfl)
      unfold BwenDsOutStruct.toWords at hm5Flat
      clear hm5
      sym =>
        fsteps_nogrp
        · fcall hSubLo; rename_i dLo hdLo
          fsteps_nogrp
          · ftactic =>
              have hdfF : f64IsFinite dualFitLo = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hdLoF : f64IsFinite dLo = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
              obtain ⟨hthFin, hDualBd⟩ := hDualFitOk hdfF
              obtain ⟨_, _, hdLoSub⟩ := hdLo hdLoF
              let Rpf : Mem 64 → Prop :=
                array64 redPtr (rws.take betaOff) ⋆
                array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
                array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                  ps1.n, ps1.p] ⋆
                array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆
                  Rtail
              refine head_wp_call
                (vs := (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64,
                  workPtr + 400#64, workPtr + 168#64, ())) rfl
                (hPrimalFit (workPtr + 64#64, redPtr + 24#64 + nShardsBv * 64#64, workPtr + 400#64,
                  workPtr + 168#64, ()) m5 _ X
                  ⟨ps1, pbuf, betaWs, w2nWs, out1, Rpf, by
                    unfold BwenDsOutMem BwenDsOutStruct.toWords
                    exact sep_cast hm5Flat (by dsimp only [Rpf]; ac_rfl), hMeta, hbetaL, hw2nL,
                   fun fitHi w2n' out2 m6 hw2n' hme2 hm6 hPFitOk => ?_⟩)
              have hm6Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
                array64 redPtr (rws.take betaOff) ⋆
                  array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
                  array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
                  array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                    ps1.n, ps1.p] ⋆
                  array64 (workPtr + 168#64) out2.toWords ⋆
                  array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                  array64 (workPtr + 400#64) w2n' ⋆
                  array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆
                    Rtail) m6 := by
                unfold BwenDsOutMem at hm6; exact sep_cast hm6 (by dsimp only [Rpf]; ac_rfl)
              unfold BwenDsOutStruct.toWords at hm6Flat
              clear hm6
              sym =>
                fsteps_nogrp
                · fcall hAddHi; rename_i pHi hpHi
                  fsteps_nogrp
                  · ftactic =>
                      have hfitF : f64IsFinite fitHi = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have hpHiF : f64IsFinite pHi = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      obtain ⟨hAllCols, hPrimalBd⟩ := hPFitOk hfitF
                      obtain ⟨_, _, hpHiAdd⟩ := hpHi hpHiF
                      let Rfin : Mem 64 → Prop :=
                        ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr (rws.take betaOff) ⋆
                        array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
                        array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
                        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                          0#64, ps1.n, ps1.p] ⋆
                        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                        array64 (workPtr + 400#64) w2n' ⋆
                        array64 (workPtr + 400#64 +
                          BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆ Rtail
                      refine head_wp_call
                        (vs := (pHi, dLo, tolBits, workPtr + 168#64, ())) rfl
                        (hFinalize (pHi, dLo, tolBits, workPtr + 168#64, ()) m6 _ X
                          ⟨out2, Rfin, by
                            unfold BwenDsOutMem BwenDsOutStruct.toWords
                            exact sep_cast hm6Flat (by dsimp only [Rfin]; ac_rfl),
                           fun okF out3 m7 hme3 hm7 hFinOk => ?_⟩)
                      let RfinNoHdr : Mem 64 → Prop :=
                        ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr (rws.take betaOff) ⋆
                        array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
                        array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
                        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                        array64 (workPtr + 400#64) w2n' ⋆
                        array64 (workPtr + 400#64 +
                          BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆ Rtail
                      have hm7E : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
                        bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆
                          BwenDsOutMem (workPtr + 168#64) out3 ⋆ RfinNoHdr) m7 :=
                        sep_cast hm7 (by dsimp only [Rfin, RfinNoHdr]; ac_rfl)
                      clear hm7
                      fsplit_wp (ds_reduce_epilogue_wp hm7E ?_)
                      intro m7f hm7f
                      cases okF
                      · obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                          [0#64, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, ps1.n,
                            ps1.p]
                          { out3 with screenedCount := totScr } w2n' m7f rfl hw2n'
                          (sep_cast hm7f (by
                            dsimp only [RfinNoHdr, Bool.false_eq_true, ↓reduceIte]; ac_rfl))
                        exact hRet0 wb' m7f hl' hm''
                      · obtain ⟨hPeq, hDeq, _, hErrOk, hgapF, hgapNN, _, _, hsubGap, hleTol⟩ :=
                          hFinOk rfl
                        let hdrOk : List (BitVec 64) :=
                          [1#64, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, ps1.n,
                            ps1.p]
                        obtain ⟨wb', hl', htk64, hm''⟩ := hRejoinRed hdrOk
                          { out3 with screenedCount := totScr } w2n' m7f rfl hw2n'
                          (sep_cast hm7f (by dsimp only [RfinNoHdr, hdrOk, ↓reduceIte]; ac_rfl))
                        exact hQ 1#64 wb' m7f hl' (Or.inr rfl) hm'' fun _ =>
                          ⟨pws, rws, hdrOk, probPtr, ps1, pbuf,
                           ⟨1#64, out3.D_lo, out3.P_hi, out3.gap_hi, out3.errCode, totScr, ps1.n,
                             ps1.p⟩,
                           hpwsB, hrwsB, htk64.symm, rfl, hLay, hMeta, rfl, hErrOk, rfl, rfl,
                           htolF, htolNN, hmodeCases, hns1, hnsLe, hbetaOff.symm,
                           hDeq.symm ▸ hdLoF, hPeq.symm ▸ hpHiF, hgapF, hgapNN,
                           hleTol htolF, hPeq.symm ▸ hDeq.symm ▸ hsubGap,
                           hthFin, hAllCols, sp, omegaHi, regHi, fitHi, dualFitLo,
                           homF, hrgF, hfitF, hdfF, hShAll, hSumOm, hSumRg,
                           hDeq.symm ▸ hdLoSub, hPeq.symm ▸ hpHiAdd,
                           fun P hVal => ⟨hDualBd P hVal, hPrimalBd P hVal⟩⟩
                  · ftactic =>
                      obtain ⟨Rw6, hRw6, hmW6⟩ :
                          ∃ Rw6 : Mem 64 → Prop,
                            Rw6 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
                              array64 redPtr (rws.take betaOff) ⋆
                              array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
                              array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
                              BwenDsOutMem (workPtr + 168#64) out2 ⋆
                              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                              array64 (workPtr + 400#64) w2n' ⋆
                              array64 (workPtr + 400#64 +
                                BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆ Rtail) ∧
                            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
                              bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆ Rw6) m6 :=
                        ⟨_, rfl, by
                          unfold BwenDsOutMem BwenDsOutStruct.toWords
                          exact sep_cast hm6Flat (by ac_rfl)⟩
                      clear hm6Flat
                      have hLift : ∀ m' : Mem 64,
                          (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
                            bwenErrPrimalNonfin, 0#64, ps1.n, ps1.p] ⋆ Rw6) m' →
                          Q (0#64, ()) m' := fun m' hm' => by
                        rw [hRw6] at hm'
                        obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrPrimalNonfin, 0#64,
                            ps1.n, ps1.p]
                          out2 w2n' m' rfl hw2n' (sep_cast hm' (by ac_rfl))
                        exact hRet0 wb' m' hl' hm''
                      sym => fsteps; tactic =>
                        refine hLift _ ?_
                        dsimp only [ivNInfBits, ivPInfBits, bwenErrPrimalNonfin,
                          bwenErrBadBuf] at *; framecalc
                · ftactic =>
                    obtain ⟨Rw6, hRw6, hmW6⟩ :
                        ∃ Rw6 : Mem 64 → Prop,
                          Rw6 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
                            array64 redPtr (rws.take betaOff) ⋆
                            array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
                            array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
                            array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                            array64 (workPtr + 400#64) w2n' ⋆
                            array64 (workPtr + 400#64 +
                              BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆ Rtail) ∧
                          (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                            0#64, ps1.n, ps1.p] ⋆
                           array64 (workPtr + 168#64) out2.toWords ⋆ Rw6) m6 :=
                      ⟨_, rfl, sep_cast hm6Flat (by unfold BwenDsOutStruct.toWords; ac_rfl)⟩
                    unfold BwenDsOutStruct.toWords at hmW6; clear hm6Flat
                    have hLift : ∀ m' : Mem 64,
                        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out2.errCode,
                          0#64, ps1.n, ps1.p] ⋆
                         array64 (workPtr + 168#64) out2.toWords ⋆ Rw6) m' →
                        Q (0#64, ()) m' := fun m' hm' => by
                      rw [hRw6] at hm'
                      obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                        [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out2.errCode, 0#64, ps1.n, ps1.p]
                        out2 w2n' m' rfl hw2n' (by
                          unfold BwenDsOutMem; exact sep_cast hm' (by ac_rfl))
                      exact hRet0 wb' m' hl' hm''
                    sym => fsteps; tactic =>
                      refine hLift _ ?_
                      dsimp only [BwenDsOutStruct.toWords, ivNInfBits, ivPInfBits,
                        bwenErrBadBuf] at *; framecalc
          · ftactic =>
              obtain ⟨Rw5, hRw5, hmW5⟩ :
                  ∃ Rw5 : Mem 64 → Prop,
                    Rw5 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr (rws.take betaOff) ⋆
                      array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
                      array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
                      BwenDsOutMem (workPtr + 168#64) out1 ⋆
                      array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                      array64 (workPtr + 400#64) w2nWs ⋆
                      array64 (workPtr + 400#64 +
                        BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆ Rtail) ∧
                    (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                      ps1.n, ps1.p] ⋆ Rw5) m5 :=
                ⟨_, rfl, by
                  unfold BwenDsOutMem BwenDsOutStruct.toWords; exact sep_cast hm5Flat (by ac_rfl)⟩
              clear hm5Flat
              have hLift : ∀ m' : Mem 64,
                  (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrDualNonfin,
                    0#64, ps1.n, ps1.p] ⋆ Rw5) m' →
                  Q (0#64, ()) m' := fun m' hm' => by
                rw [hRw5] at hm'
                obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                  [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrDualNonfin, 0#64, ps1.n, ps1.p]
                  out1 w2nWs m' rfl hw2nL (sep_cast hm' (by ac_rfl))
                exact hRet0 wb' m' hl' hm''
              sym => fsteps; tactic =>
                refine hLift _ ?_
                dsimp only [ivNInfBits, ivPInfBits, bwenErrDualNonfin, bwenErrBadBuf] at *
                framecalc
        · ftactic =>
            obtain ⟨Rw5, hRw5, hmW5⟩ :
                ∃ Rw5 : Mem 64 → Prop,
                  Rw5 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr (rws.take betaOff) ⋆
                    array64 (redPtr + 24#64 + nShardsBv * 64#64) betaWs ⋆
                    array64 (redPtr + 24#64 + nShardsBv * 64#64 + ps1.p * 8#64) thetaWs ⋆
                    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                    array64 (workPtr + 400#64) w2nWs ⋆
                    array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat))) tailRest ⋆
                      Rtail) ∧
                  (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                    ps1.n, ps1.p] ⋆
                   array64 (workPtr + 168#64) out1.toWords ⋆ Rw5) m5 :=
              ⟨_, rfl, sep_cast hm5Flat (by unfold BwenDsOutStruct.toWords; ac_rfl)⟩
            unfold BwenDsOutStruct.toWords at hmW5; clear hm5Flat
            have hLift : ∀ m' : Mem 64,
                (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out1.errCode, 0#64,
                  ps1.n, ps1.p] ⋆
                 array64 (workPtr + 168#64) out1.toWords ⋆ Rw5) m' →
                Q (0#64, ()) m' := fun m' hm' => by
              rw [hRw5] at hm'
              obtain ⟨wb', hl', _, hm''⟩ := hRejoinRed
                [0#64, ivNInfBits, ivPInfBits, ivPInfBits, out1.errCode, 0#64, ps1.n, ps1.p]
                out1 w2nWs m' rfl hw2nL (by unfold BwenDsOutMem; exact sep_cast hm' (by ac_rfl))
              exact hRet0 wb' m' hl' hm''
            sym => fsteps; tactic =>
              refine hLift _ ?_
              dsimp only [BwenDsOutStruct.toWords, ivNInfBits, ivPInfBits, bwenErrBadBuf] at *
              framecalc

private theorem ds_reduce_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr workPtr tolBits nShardsBv modeFlag tBv : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3b : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hwwsGe50 : 50 ≤ wws.length) (hrwsB : bytes64 rws = rb) (h8rws : 8 * rws.length ≤ 2 ^ 64)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = rws.getD 0 0#64) (hnsEq : nShardsBv = rws.getD 1 0#64)
    (hmdEq : modeFlag = rws.getD 2 0#64)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hmodeCases : modeFlag = 0#64 ∨ (modeFlag = 1#64 ∧ ps1.nGroups = 0#64))
    (htBv : tBv.toNat = (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1))
    (hns1 : 1 ≤ nShardsBv.toNat)
    (hnsLe : nShardsBv.toNat ≤ (if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1))
    (hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length)
    (hw2nFit : 2 * ps1.n.toNat ≤ tailW.length)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hRet0Red : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (h3bFull : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b) :
    wp Γ Q X (dsReduceLoopSub redPtr workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p
      (workPtr + 400#64) tolBits nShardsBv modeFlag tBv (nShardsBv * 64#64)) m3b := by
  unfold dsReduceLoopSub
  have hnM := hMeta.2.1; have hp1 := hMeta.2.2.1; have hpM := hMeta.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  let nShards := nShardsBv.toNat
  let targetN := if modeFlag = 1#64 then ps1.p.toNat else psEffNg ps1
  have htN_leP : targetN ≤ ps1.p.toNat := by
    dsimp only [targetN]; split
    · exact Nat.le_refl _
    · unfold psEffNg; have hngP := hMeta.2.2.2.2.1; split <;> omega
  refine wp_loop_inv_same (ts := [f64, f64, i64, i64, i64])
    (fun (omegaHi, regHi, _totScr, prevEnd, t, ()) =>
      t.toNat ≤ nShards ∧ prevEnd.toNat ≤ targetN ∧
      (t.toNat = 0 → prevEnd.toNat = 0) ∧
      f64IsFinite omegaHi = true ∧ f64IsFinite regHi = true ∧
      (∀ k : Fin nShards, k.val < t.toNat →
        ∃ sh : ShardHdr,
          decodeShardHdr ((rws.drop (3 + 8 * k.val)).take 8) = some sh ∧
          sh.status = 1#64 ∧ sh.modeFlag = modeFlag ∧
          sh.sStart.toNat < sh.sEnd.toNat ∧ sh.sEnd.toNat ≤ targetN ∧
          f64IsFinite sh.conjHi = true ∧ f64IsFinite sh.regHi = true ∧
          (k.val = 0 → sh.sStart.toNat = 0) ∧
          (k.val + 1 = t.toNat → sh.sEnd.toNat = prevEnd.toNat) ∧
          ∀ (hk1 : k.val + 1 < t.toNat),
            sh.sEnd.toNat = (rws.getD (3 + 8 * (k.val + 1) + 1) 0#64).toNat) ∧
      finSum (fun k : Fin nShards =>
        if k.val < t.toNat then f64ValRat (rws.getD (3 + 8 * k.val + 4) 0#64) else 0) ≤
        f64ValRat omegaHi ∧
      finSum (fun k : Fin nShards =>
        if k.val < t.toNat then f64ValRat (rws.getD (3 + 8 * k.val + 5) 0#64) else 0) ≤
        f64ValRat regHi)
    (fun (_, _, _, _, t, ()) => nShards - t.toNat)
    (fun Jt hJt => by
      sym => fsteps_nogrp; tactic =>
        have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        refine ⟨by rw [h0]; exact Nat.zero_le _, by rw [h0]; exact Nat.zero_le _,
          fun _ => rfl, f64IsFinite_zero, f64IsFinite_zero, fun _ h => by rw [h0] at h; omega,
          by rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by rw [h0]; simp), finSum_zero,
            hz0]; decide,
          by rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by rw [h0]; simp), finSum_zero,
            hz0]; decide⟩)
    (fun Jt (omegaHi, regHi, totScr, prevEnd, t, ()) hinvT ihT => ?_)
  rcases hinvT with ⟨htLe, hpeLe, hpe0, homF, hrgF, hShDone, hSumOm, hSumRg⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have htLt : t.toNat < nShards := by omega
        have ht1 := bv64_add1_toNat t (by omega)
        let offT := 3 + 8 * t.toNat
        have hoffFit : offT + 8 ≤ rws.length := by dsimp only [offT, nShards]; omega
        have hshAddr : redPtr + BitVec.ofNat 64 (8 * offT) = redPtr + (24#64 + t * 64#64) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          have h24 : (24#64).toNat = 24 := rfl
          have h64 : (64#64).toNat = 64 := rfl
          simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, h24, h64]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp only [offT]; omega
        obtain ⟨Rsh, hRsh, hmSh⟩ :
            ∃ Rsh : Mem 64 → Prop,
              Rsh = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
                array64 redPtr (rws.take offT) ⋆
                array64 (redPtr + (24#64 + t * 64#64) + 64#64) (rws.drop (offT + 8)) ⋆
                array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                  ps1.n, ps1.p] ⋆
                BwenDsOutMem (workPtr + 168#64) outInit ⋆
                array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
              (array64 (redPtr + (24#64 + t * 64#64))
                [rws.getD offT 0#64, rws.getD (offT + 1) 0#64,
                 rws.getD (offT + 2) 0#64, rws.getD (offT + 3) 0#64,
                 rws.getD (offT + 4) 0#64, rws.getD (offT + 5) 0#64,
                 rws.getD (offT + 6) 0#64, rws.getD (offT + 7) 0#64] ⋆ Rsh) m3b := by
          refine ⟨_, rfl, ?_⟩
          have h1 := h3bFull ()
          rw [array64_split_at redPtr rws offT (by omega),
              array64_split_at _ (rws.drop offT) 8 (by simp; omega),
              getD_drop_take8 rws offT hoffFit, List.drop_drop, hshAddr,
              show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl] at h1
          exact sep_cast h1 (by ac_rfl)
        have hWrErr : ∀ (ec : BitVec 64) (mE : Mem 64),
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, ec, 0#64, ps1.n, ps1.p] ⋆
              (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
               BwenDsOutMem (workPtr + 168#64) outInit ⋆
               array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
               array64 (workPtr + 400#64) tailW ⋆ Rtail)) mE →
            Q (0#64, ()) mE := fun ec mE hmE =>
          hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, ec, 0#64, ps1.n, ps1.p]
            outInit s4_0 a2_0 tailW mE rfl hs4L0 ha2L0 htailL (sep_cast hmE (by ac_rfl))
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_step_grp0 (fun mF => mF = m3b) (fun J1 hJ1 => ?_) (fun _ mF hmF => ?_)
            rotate_left
            · subst mF
              obtain ⟨Re1, hRe1, hmE1⟩ :
                  ∃ Re1 : Mem 64 → Prop,
                    Re1 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
                      BwenDsOutMem (workPtr + 168#64) outInit ⋆
                      array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                      array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                    (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                      ps1.n, ps1.p] ⋆ Re1) m3b :=
                ⟨_, rfl, sep_cast (h3bFull ()) (by ac_rfl)⟩
              clear hmSh
              sym => fsteps; tactic =>
                rw [hRe1] at *; refine hWrErr bwenErrBadBuf _ ?_
                dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc
            sym =>
              fsteps_nogrp
              all_goals ftactic => try exact rfl
              ftactic =>
                  refine wp_step_grp0 (fun mF => mF = m3b) (fun J2 hJ2 => ?_) (fun _ mF hmF => ?_)
                  rotate_left
                  · subst mF
                    obtain ⟨Re2, hRe2, hmE2⟩ :
                        ∃ Re2 : Mem 64 → Prop,
                          Re2 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
                            BwenDsOutMem (workPtr + 168#64) outInit ⋆
                            array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                            array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                          (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                            0#64, ps1.n, ps1.p] ⋆ Re2) m3b :=
                      ⟨_, rfl, sep_cast (h3bFull ()) (by ac_rfl)⟩
                    clear hmSh
                    sym => fsteps; tactic =>
                      rw [hRe2] at *; refine hWrErr bwenErrDualInfeas _ ?_
                      dsimp only [ivNInfBits, ivPInfBits, bwenErrDualInfeas, bwenErrBadBuf] at *
                      framecalc
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => try exact rfl
                    fcall hAddHi; rename_i omN hOmN
                    fsteps_nogrp
                    fcall hAddHi; rename_i rgN hRgN
                    ftactic =>
                      refine wp_step_grp0 (fun mF => mF = m3b) (fun J3 hJ3 => ?_) (fun _ mF hmF =>
                        ?_)
                      rotate_left
                      · subst mF
                        obtain ⟨Re3, hRe3, hmE3⟩ :
                            ∃ Re3 : Mem 64 → Prop,
                              Re3 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
                                BwenDsOutMem (workPtr + 168#64) outInit ⋆
                                array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                                array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                              (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
                                bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆ Re3) m3b :=
                          ⟨_, rfl, sep_cast (h3bFull ()) (by ac_rfl)⟩
                        clear hmSh
                        sym => fsteps; tactic =>
                          rw [hRe3] at *; refine hWrErr bwenErrDualNonfin _ ?_
                          dsimp only [ivNInfBits, ivPInfBits, bwenErrDualNonfin,
                            bwenErrBadBuf] at *; framecalc
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic => try exact rfl
                        · tactic => rw [ht1]; omega
                        · tactic =>
                            have homNF : f64IsFinite omN = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            have hrgNF : f64IsFinite rgN = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            obtain ⟨_, hcjF, haddOm⟩ := hOmN homNF
                            obtain ⟨_, hrgStepF, haddRg⟩ := hRgN hrgNF
                            refine ⟨by rw [ht1]; omega, by omega, fun h => by rw [ht1] at h; omega,
                              homNF, hrgNF, fun k hk => ?_, ?_, ?_⟩
                            · rw [ht1] at hk
                              by_cases hkt : k.val < t.toNat
                              · obtain ⟨sh, hdec, hst, hfl, hs01, hs1t, hcf, hrf, hz, hlast,
                                  hadj⟩ := hShDone k hkt
                                refine ⟨sh, hdec, hst, hfl, hs01, hs1t, hcf, hrf, hz,
                                  fun h => by rw [ht1] at h; omega, fun hk1 => ?_⟩
                                rw [ht1] at hk1
                                by_cases heq : k.val + 1 = t.toNat
                                · rw [hlast heq, heq]
                                  have hs0Eq : rws.getD (offT + 1) 0#64 = prevEnd := by assumption
                                  dsimp only [offT] at hs0Eq; rw [hs0Eq]
                                · exact hadj (by omega)
                              · have hkeq : k.val = t.toNat := by omega
                                rw [hkeq]
                                let sh : ShardHdr :=
                                  ⟨rws.getD offT 0#64, rws.getD (offT + 1) 0#64,
                                   rws.getD (offT + 2) 0#64, rws.getD (offT + 3) 0#64,
                                   rws.getD (offT + 4) 0#64, rws.getD (offT + 5) 0#64,
                                   rws.getD (offT + 6) 0#64, rws.getD (offT + 7) 0#64⟩
                                refine ⟨sh, by rw [getD_drop_take8 rws offT hoffFit]; rfl,
                                  by dsimp only [sh]; assumption,
                                  by dsimp only [sh]; assumption,
                                  by dsimp only [sh]; assumption,
                                  by dsimp only [sh]; omega,
                                  by dsimp only [sh]; exact hcjF,
                                  by dsimp only [sh]; exact hrgStepF,
                                  fun ht0 => by
                                    dsimp only [sh]
                                    have : rws.getD (offT + 1) 0#64 = prevEnd := by assumption
                                    rw [this]; exact hpe0 ht0,
                                  fun _ => rfl,
                                  fun h => by rw [ht1] at h; omega⟩
                            · rw [ht1, finSum_step_ds t.toNat htLt]; dsimp only [offT] at haddOm
                              grind
                            · rw [ht1, finSum_step_ds t.toNat htLt]; dsimp only [offT] at haddRg
                              grind
    · ftactic =>
        obtain ⟨Re4, hRe4, hmE4⟩ :
            ∃ Re4 : Mem 64 → Prop,
              Re4 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
                BwenDsOutMem (workPtr + 168#64) outInit ⋆
                array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
              (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                ps1.n, ps1.p] ⋆ Re4) m3b :=
          ⟨_, rfl, sep_cast (h3bFull ()) (by ac_rfl)⟩
        sym => fsteps; tactic =>
          rw [hRe4] at *
          refine hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p]
            outInit s4_0 a2_0 tailW _ rfl hs4L0 ha2L0 htailL ?_
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc
    · ftactic =>
        have htEq : t.toNat = nShards := by omega
        have hpeEq : prevEnd = tBv := by assumption
        have hpeEnd : prevEnd.toNat = targetN := by rw [hpeEq]; exact htBv
        let sp : ShardPartition targetN nShards :=
          { sPtr := fun k =>
            if k.val < nShards then (rws.getD (3 + 8 * k.val + 1) 0#64).toNat else targetN
            hsPtr0 := by
              simp only [show 0 < nShards by omega, ↓reduceIte]
              obtain ⟨sh, hdec, _, _, _, _, _, _, hz, _, _⟩ := hShDone ⟨0, by omega⟩ (by omega)
              rw [getD_drop_take8 rws (3 + 8 * 0) (by omega), decodeShardHdr_of_list,
                  Option.some.injEq] at hdec
              subst hdec; exact hz rfl
            hsPtrLast := by simp
            hsPtrMono := fun k => by
              obtain ⟨sh, hdec, _, _, hlt, _, _, _, _, hlast, hadj⟩ := hShDone k (by omega)
              rw [getD_drop_take8 rws (3 + 8 * k.val) (by omega), decodeShardHdr_of_list,
                  Option.some.injEq] at hdec
              subst hdec
              simp only [Fin.val_castSucc, Fin.val_succ, k.isLt, ↓reduceIte]
              split
              · rw [← hadj (by omega)]; exact hlt
              · rw [← hpeEnd, ← hlast (by omega)]; exact hlt }
        have hShAll : ∀ k : Fin nShards,
            ∃ sh : ShardHdr,
              decodeShardHdr ((rws.drop (3 + 8 * k.val)).take 8) = some sh ∧
              sh.status = 1#64 ∧ sh.modeFlag = modeFlag ∧
              sh.sStart.toNat = sp.start k ∧ sh.sEnd.toNat = sp.stop k ∧
              f64IsFinite sh.conjHi = true ∧ f64IsFinite sh.regHi = true := fun k => by
          obtain ⟨sh, hdec, hst, hfl, _, _, hcf, hrf, _, hlast, hadj⟩ := hShDone k (by omega)
          have hd2 := hdec
          rw [getD_drop_take8 rws (3 + 8 * k.val) (by omega), decodeShardHdr_of_list,
              Option.some.injEq] at hd2
          refine ⟨sh, hdec, hst, hfl, ?_, ?_, hcf, hrf⟩
          · simp only [ShardPartition.start, sp, Fin.val_castSucc, k.isLt, ↓reduceIte]; rw [← hd2]
          · simp only [ShardPartition.stop, sp, Fin.val_succ]
            split
            · exact hadj (by omega)
            · exact (hlast (by omega)).trans hpeEnd
        have hOmFinal : finSum (fun k : Fin nShards =>
          f64ValRat (rws.getD (3 + 8 * k.val + 4) 0#64)) ≤ f64ValRat omegaHi := by
          rw [← finSum_congr (f := fun k : Fin nShards =>
                if k.val < t.toNat then f64ValRat (rws.getD (3 + 8 * k.val + 4) 0#64) else 0)
                (fun k => by simp [show k.val < t.toNat by omega])]
          exact hSumOm
        have hRgFinal : finSum (fun k : Fin nShards =>
          f64ValRat (rws.getD (3 + 8 * k.val + 5) 0#64)) ≤ f64ValRat regHi := by
          rw [← finSum_congr (f := fun k : Fin nShards =>
                if k.val < t.toNat then f64ValRat (rws.getD (3 + 8 * k.val + 5) 0#64) else 0)
                (fun k => by simp [show k.val < t.toNat by omega])]
          exact hSumRg
        fsplit_wp (ds_reduce_tail_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize
          hwwsGe50 hrwsB h8rws hs4L0 ha2L0 htailL hpwsB hLay hMeta
          htolEq hnsEq hmdEq htolF htolNN hmodeCases hns1 hnsLe hbetaOff hw2nFit
          homF hrgF sp hShAll hOmFinal hRgFinal hRet0 hBackAll hQ (h3bFull ()))

private theorem ds_reduce_mode0_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr rlen workPtr tolBits nShardsBv modeFlag : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail Rhdr : Mem 64 → Prop} {m3b : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hrlen : rlen.toNat = rb.length)
    (hwwsGe50 : 50 ≤ wws.length) (hrwsL : 8 * rws.length = rb.length)
    (hrwsB : bytes64 rws = rb) (h8rws : 8 * rws.length ≤ 2 ^ 64)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = rws.getD 0 0#64) (hnsEq : nShardsBv = rws.getD 1 0#64)
    (hmdEq : modeFlag = rws.getD 2 0#64)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hm0 : modeFlag = 0#64)
    (hw2nFit : 2 * ps1.n.toNat ≤ tailW.length)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hRet0Red : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (h3bFull : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b)
    (hmHdr : (array64 (workPtr + 64#64) [ps1.n, ps1.p, ps1.nGroups, ps1.pX, ps1.pY,
        ps1.pLamPos, ps1.pLamNeg, ps1.pRho, ps1.pLo, ps1.pHi, ps1.pGroupPtr,
        ps1.pGroupKind, ps1.pGroupW] ⋆
      array64 redPtr [tolBits, nShardsBv, modeFlag] ⋆ Rhdr) m3b) :
    wp Γ Q X (dsReduceModeSub redPtr rlen workPtr (workPtr + 64#64) (workPtr + 168#64)
      ps1.n ps1.p (workPtr + 400#64) tolBits nShardsBv modeFlag) m3b := by
  unfold dsReduceModeSub
  have hnM := hMeta.2.1; have hp1 := hMeta.2.2.1; have hpM := hMeta.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  let ngVal : BitVec 64 := if ps1.nGroups = 0#64 then 1#64 else ps1.nGroups
  have hngValN : ngVal.toNat = psEffNg ps1 := by
    dsimp only [ngVal]; unfold psEffNg
    by_cases h0 : ps1.nGroups = 0#64
    · simp [h0]
    · have hne : (ps1.nGroups.toNat == 0) = false :=
        beq_false_of_ne (fun h => h0 (BitVec.eq_of_toNat_eq h))
      simp [h0, hne]
  rw [hm0]
  refine wp_step_grp0 (fun m => m = m3b)
    (fun _ _ => by sym => fsteps_nogrp; tactic => exact rfl)
    (fun _ mF hmF => ?_)
  subst mF
  refine wp_step_val ngVal (fun _ _ => ?_) (fun _ => ?_)
  · sym => fsteps_nogrp; ftactic =>
      refine wp_step_val ngVal (fun _ _ => ?_) (fun _ => by
        sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)
      sym =>
        fsteps_nogrp
        · tactic =>
            have h0 : ps1.nGroups = 0#64 := by assumption
            exact ⟨rfl, by simp [ngVal, h0]⟩
        · tactic =>
            have hne : ps1.nGroups ≠ 0#64 := by assumption
            exact ⟨rfl, by simp [ngVal, hne]⟩
  · clear hmHdr
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        try exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
      ftactic =>
        have hne : nShardsBv ≠ 0#64 := by assumption
        have hnsLeV : nShardsBv.toNat ≤ ngVal.toNat := by bv_omega
        have hEq : rlen = 24#64 + nShardsBv * 64#64 + (ps1.p + ps1.n) * 8#64 := by assumption
        have hEffLeP : psEffNg ps1 ≤ ps1.p.toNat := by
          unfold psEffNg; have hngP := hMeta.2.2.2.2.1; split <;> omega
        have hns1 : 1 ≤ nShardsBv.toNat := by
          have : nShardsBv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length := by
          have h1 := congrArg BitVec.toNat hEq
          have hpn : (ps1.p + ps1.n).toNat = ps1.p.toNat + ps1.n.toNat :=
            bv64_add_toNat ps1.p ps1.n (by omega)
          have h8 : (8#64).toNat = 8 := rfl
          have h24 : (24#64).toNat = 24 := rfl
          have h64 : (64#64).toNat = 64 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_mul, hpn, h8, h24, h64] at h1
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        have h1 :=
          ds_reduce_loop_wp (X := X) (tBv := ngVal) hAddHi hSubLo hDualFit hPrimalFit hFinalize
          hwwsGe50 hrwsB h8rws hs4L0 ha2L0 htailL hpwsB hLay hMeta
          htolEq hnsEq hmdEq htolF htolNN (Or.inl hm0)
          (by rw [hm0]; simp only [show (0#64 = 1#64) ↔ False by decide, ↓reduceIte]; exact hngValN)
          hns1 (by rw [hm0]; simp only [show (0#64 = 1#64) ↔ False by decide, ↓reduceIte]; omega)
          hbetaOff hw2nFit hRet0 hBackAll hRet0Red hQ h3bFull
        rw [hm0] at h1; fsplit_wp h1

private theorem ds_reduce_mode1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr rlen workPtr tolBits nShardsBv modeFlag : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail Rhdr : Mem 64 → Prop} {m3b : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hrlen : rlen.toNat = rb.length)
    (hwwsGe50 : 50 ≤ wws.length) (hrwsL : 8 * rws.length = rb.length)
    (hrwsB : bytes64 rws = rb) (h8rws : 8 * rws.length ≤ 2 ^ 64)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = rws.getD 0 0#64) (hnsEq : nShardsBv = rws.getD 1 0#64)
    (hmdEq : modeFlag = rws.getD 2 0#64)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hm1 : modeFlag = 1#64)
    (hw2nFit : 2 * ps1.n.toNat ≤ tailW.length)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hRet0Red : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (h3bFull : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b)
    (hmHdr : (array64 (workPtr + 64#64) [ps1.n, ps1.p, ps1.nGroups, ps1.pX, ps1.pY,
        ps1.pLamPos, ps1.pLamNeg, ps1.pRho, ps1.pLo, ps1.pHi, ps1.pGroupPtr,
        ps1.pGroupKind, ps1.pGroupW] ⋆
      array64 redPtr [tolBits, nShardsBv, modeFlag] ⋆ Rhdr) m3b) :
    wp Γ Q X (dsReduceModeSub redPtr rlen workPtr (workPtr + 64#64) (workPtr + 168#64)
      ps1.n ps1.p (workPtr + 400#64) tolBits nShardsBv modeFlag) m3b := by
  unfold dsReduceModeSub
  have hnM := hMeta.2.1; have hpM := hMeta.2.2.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  rw [hm1]
  refine wp_step_grp0 (fun m => m = m3b ∧ ps1.nGroups = 0#64)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic =>
            exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
              ps1.p] outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
        · tactic => exact ⟨rfl, by assumption⟩)
    (fun _ mF ⟨hmF, hng0⟩ => ?_)
  subst mF
  refine wp_step_val ps1.p
    (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)
    (fun _ => ?_)
  clear hmHdr
  sym =>
    fsteps_nogrp
    all_goals ftactic =>
      try exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
        ps1.p] outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
    ftactic =>
      have hne : nShardsBv ≠ 0#64 := by assumption
      have hnsLeP : nShardsBv.toNat ≤ ps1.p.toNat := by bv_omega
      have hEq : rlen = 24#64 + nShardsBv * 64#64 + (ps1.p + ps1.n) * 8#64 := by assumption
      have hns1 : 1 ≤ nShardsBv.toNat := by
        have : nShardsBv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
      have hbetaOff : 3 + 8 * nShardsBv.toNat + ps1.p.toNat + ps1.n.toNat = rws.length := by
        have h1 := congrArg BitVec.toNat hEq
        have hpn : (ps1.p + ps1.n).toNat = ps1.p.toNat + ps1.n.toNat :=
          bv64_add_toNat ps1.p ps1.n (by omega)
        have h8 : (8#64).toNat = 8 := rfl
        have h24 : (24#64).toNat = 24 := rfl
        have h64 : (64#64).toNat = 64 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_mul, hpn, h8, h24, h64] at h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      have h1 :=
        ds_reduce_loop_wp (X := X) (tBv := ps1.p) hAddHi hSubLo hDualFit hPrimalFit hFinalize
        hwwsGe50 hrwsB h8rws hs4L0 ha2L0 htailL hpwsB hLay hMeta
        htolEq hnsEq hmdEq htolF htolNN (Or.inr ⟨hm1, hng0⟩)
        (by rw [hm1]; simp only [↓reduceIte])
        hns1 (by rw [hm1]; simp only [↓reduceIte]; exact hnsLeP)
        hbetaOff hw2nFit hRet0 hBackAll hRet0Red hQ h3bFull
      rw [hm1] at h1; fsplit_wp h1

private theorem ds_reduce_post_meta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr redPtr rlen workPtr wlen : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hrlen : rlen.toNat = rb.length) (hwlen : wlen.toNat = wb.length)
    (hwwsL : 8 * wws.length = wb.length) (hwwsGe50 : 50 ≤ wws.length)
    (hrwsL : 8 * rws.length = rb.length) (hrwsB : bytes64 rws = rb)
    (h8rws : 8 * rws.length ≤ 2 ^ 64) (hrwsGe3 : 3 ≤ rws.length)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') → Q (rc, ()) m')
    (hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        (bytes redPtr rb ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
           0#64] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3) :
    wp Γ Q X (dsReducePostMetaSub redPtr rlen workPtr wlen 400#64 (workPtr + 64#64) (workPtr +
      168#64)) m3 := by
  unfold dsReducePostMetaSub
  have hn1 := hMeta.1; have hnM := hMeta.2.1
  have hp1 := hMeta.2.2.1; have hpM := hMeta.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hRet0Red : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      Q (0#64, ()) m' := fun hdr out' s4' a2' tail' m' hh hs ha ht hm' => by
    have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' := by
      rw [← hrwsB, ← array64_eq_bytes redPtr rws h8rws]; exact hm'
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
          array64 redPtr rws ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
        (array64 (workPtr + 64#64) [ps1.n, ps1.p, ps1.nGroups, ps1.pX, ps1.pY,
            ps1.pLamPos, ps1.pLamNeg, ps1.pRho, ps1.pLo, ps1.pHi, ps1.pGroupPtr,
            ps1.pGroupKind, ps1.pGroupW] ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
           0#64] ⋆
         Rnp) m3 := by
    refine ⟨_, rfl, ?_⟩
    rw [← hrwsB, ← array64_eq_bytes redPtr rws h8rws] at hm3Prob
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
      have h3bFull : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p] ⋆
          BwenDsOutMem (workPtr + 168#64) outInit ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b := fun () => by
        rw [hRnp] at hm3b; unfold ProbMem BwenProbMem BwenProbStruct.toWords
        exact sep_cast hm3b (by ac_rfl)
      let tolBits := rws.getD 0 0#64
      let nShardsBv := rws.getD 1 0#64
      let modeFlag := rws.getD 2 0#64
      let nShards := nShardsBv.toNat
      have hRedHdrSplit : array64 redPtr rws =
          (array64 redPtr [tolBits, nShardsBv, modeFlag] ⋆
            array64 (redPtr + 24#64) (rws.drop 3)) := by
        rw [array64_split_at redPtr rws 3 hrwsGe3]
        have htk3 : rws.take 3 = [tolBits, nShardsBv, modeFlag] := by
          dsimp only [tolBits, nShardsBv, modeFlag]
          match rws, hrwsGe3 with | _ :: _ :: _ :: _, _ => rfl
        rw [htk3, show redPtr + BitVec.ofNat 64 (8 * 3) = redPtr + 24#64 from rfl]
      obtain ⟨Rhdr, hRhdr, hmHdr⟩ :
          ∃ Rhdr : Mem 64 → Prop,
            Rhdr = (array64 ps1.pX pbuf.xWs ⋆ array64 ps1.pY pbuf.yWs ⋆
              array64 ps1.pLamPos pbuf.lpWs ⋆ array64 ps1.pLamNeg pbuf.lnWs ⋆
              array64 ps1.pRho pbuf.rhoWs ⋆ array64 ps1.pLo pbuf.loWs ⋆ array64 ps1.pHi pbuf.hiWs ⋆
              (if ps1.nGroups = 0#64 then emp
               else array (t := i32) ps1.pGroupPtr pbuf.gPtrWs ⋆
                    array (t := i32) ps1.pGroupKind pbuf.gKindWs ⋆
                    array64 ps1.pGroupW pbuf.gWws) ⋆
              array64 (redPtr + 24#64) (rws.drop 3) ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
                ps1.p] ⋆
              BwenDsOutMem (workPtr + 168#64) outInit ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
            (array64 (workPtr + 64#64) [ps1.n, ps1.p, ps1.nGroups, ps1.pX, ps1.pY,
                ps1.pLamPos, ps1.pLamNeg, ps1.pRho, ps1.pLo, ps1.pHi, ps1.pGroupPtr,
                ps1.pGroupKind, ps1.pGroupW] ⋆
             array64 redPtr [tolBits, nShardsBv, modeFlag] ⋆ Rhdr) m3b := by
        refine ⟨_, rfl, ?_⟩
        have hf := h3bFull ()
        rw [hRedHdrSplit] at hf
        unfold ProbMem BwenProbMem BwenProbStruct.toWords at hf
        exact sep_cast hf (by ac_rfl)
      clear hm3b
      sym =>
        fsteps_nogrp
        · tactic =>
            exact hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
              ps1.p]
              outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
        · ftactic =>
            have hw2nFit : 2 * ps1.n.toNat ≤ tailW.length := by
              have hle : (400#64 + 2#64 * ps1.n * 8#64).toNat ≤ wlen.toNat := by bv_omega
              have h400 : (400#64).toNat = 400 := rfl
              have h2 : (2#64).toNat = 2 := rfl
              have h8 : (8#64).toNat = 8 := rfl
              simp only [BitVec.toNat_add, BitVec.toNat_mul, h400, h2, h8] at hle
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)] at hle; omega
            refine wp_step_grp0 (fun mF => mF = m3b) (fun Jbp hJbp => ?_) (fun _ mF hmF => ?_)
            rotate_left
            · subst mF
              obtain ⟨Rbp, hRbp, hmBp⟩ :
                  ∃ Rbp : Mem 64 → Prop,
                    Rbp = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 redPtr rws ⋆
                      BwenDsOutMem (workPtr + 168#64) outInit ⋆
                      array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                      array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                    (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
                      ps1.n, ps1.p] ⋆ Rbp) m3b :=
                ⟨_, rfl, sep_cast (h3bFull ()) (by ac_rfl)⟩
              clear hmHdr
              sym => fsteps; tactic =>
                rw [hRbp] at *
                refine hRet0Red [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64,
                  ps1.n, ps1.p]
                  outInit s4_0 a2_0 tailW _ rfl hs4L0 ha2L0 htailL ?_
                dsimp only [ivNInfBits, ivPInfBits, bwenErrBadProb, bwenErrBadBuf] at *; framecalc
            sym =>
              fsteps_nogrp
              all_goals ftactic => try exact rfl
              ftactic =>
                  have htolF : f64IsFinite tolBits = true :=
                    (f64IsFinite_iff_expMask tolBits).mpr (by assumption)
                  have htolNN : 0 ≤ f64ValRat tolBits :=
                    (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
                  have hmodeLe1 : modeFlag.toNat ≤ 1 := by bv_omega
                  have hmode01 : modeFlag = 0#64 ∨ modeFlag = 1#64 := by
                    rcases (show modeFlag.toNat = 0 ∨ modeFlag.toNat = 1 by omega) with h0 | h1
                    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
                    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
                  rcases hmode01 with hm0 | hm1
                  · fsplit_wp (ds_reduce_mode0_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize
                      hrlen hwwsGe50 hrwsL hrwsB h8rws hs4L0 ha2L0 htailL hpwsB hLay hMeta
                      rfl rfl rfl htolF htolNN hm0 hw2nFit hRet0 hBackAll hRet0Red hQ h3bFull hmHdr)
                  · fsplit_wp (ds_reduce_mode1_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize
                      hrlen hwwsGe50 hrwsL hrwsB h8rws hs4L0 ha2L0 htailL hpwsB hLay hMeta
                      rfl rfl rfl htolF htolNN hm1 hw2nFit hRet0 hBackAll hRet0Red hQ h3bFull hmHdr)

public theorem bwen_dual_shard_reduce_bytes_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hParse : Γ.Has "bwen_ds_parse_prob_bytes" bwenParseProbBytesSpec)
    (hValMeta : Γ.Has "bwen_ds_validate_meta" bwenDsValidateMetaSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec) :
    ∀ xs m Q X, bwenDualShardReduceBytesSpec xs m Q X →
      Func.wp Γ bwen_dual_shard_reduce_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, redPtr, rlen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, rb, wb, R, hm, hplen, hrlen, hwlen, hpb60, hrb60, hwb60, hQ⟩
  refine func_wp_eq (dsReduceSplit_eq probPtr plen redPtr rlen workPtr wlen) ?_
  refine ds_reduce_entry_slice_wp hm hrlen hwlen hrb60 hwb60 hQ ?_
  intro rws wws ps0 out0 s4_0 a2_0 tailW m8 hwwsL hwwsGe50 hrwsL hrwsB h8rws hrwsGe3
    hs4L0 ha2L0 htailL hm8Fixed
  refine ds_reduce_out_init_wp hm8Fixed ?_
  intro m2 hm2Out
  unfold dsReducePostParseSub
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
    certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk }
  have hmParse : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps0 ⋆
      (bytes redPtr rb ⋆
       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ R)) m2 := sep_cast hm2Out (by ac_rfl)
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  have hJoinFixed : ∀ (hdr : List (BitVec 64)) (ps' : BwenProbStruct) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆
        array64 workPtr hdr ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
        BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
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
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆
        array64 workPtr hdr ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
        BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' →
      Q (0#64, ()) m' := fun hdr ps' out' s4' a2' tail' m' hh hs ha ht hm' => by
    obtain ⟨wb', hlen', _, hm''⟩ := hJoinFixed hdr ps' out' s4' a2' tail' m' hh hs ha ht hm'
    exact hRet0 wb' m' hlen' hm''
  refine wp_step_grp0
    (fun mF => ∃ psF : BwenProbStruct,
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
          0#64] ⋆
        BwenProbMem (workPtr + 64#64) psF ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ R) mF)
    (fun Jbad hJbad => ?_)
    (fun _ mF ⟨psF, hmF⟩ => by
      obtain ⟨Rbad, hRbad, hmBad⟩ :
          ∃ Rbad : Mem 64 → Prop,
            Rbad = (bytes probPtr pb ⋆ bytes redPtr rb ⋆ BwenProbMem (workPtr + 64#64) psF ⋆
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
      (bytes redPtr rb ⋆
       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3 := by
    have h1 : ((bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ emp) ⋆
        (bytes redPtr rb ⋆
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
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes redPtr rb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' s4' a2' tail' m' hh hs ha ht hm'
    have h1 :=
      hFromProb (bytes redPtr rb ⋆ array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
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
          have h1 := hFromProb (bytes redPtr rb ⋆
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
          fsplit_wp (ds_reduce_post_meta_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize
            hrlen hwlen hwwsL hwwsGe50 hrwsL hrwsB h8rws hrwsGe3 hs4L0 ha2L0 htailL
            hpwsB hLay (hokM rfl) hRet0 hBackAll hQ hm3Prob)

#assert_std3 bwen_dual_shard_reduce_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryReduce
