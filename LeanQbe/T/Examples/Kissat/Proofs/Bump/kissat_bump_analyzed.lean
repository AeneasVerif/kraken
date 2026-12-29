/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Bump
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.BumpAnalyzedHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Bump.BumpPhase1
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof of `kissat_bump_analyzed` (`Proofs.Bump.kissat_bump_analyzed`)

Verified against `bumpAnalyzedSpec` via direct `O(1)` head-step proofs (zero `FullMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Src.Bump LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers LeanQbe.T.Examples.Kissat.Spec.Bump

/-! ## 0. Pure Bounds, `BumpMem` Reassociation & `O(1)` Head-Step Micro-Kit -/

private def BumpArrsRem (h : FullHdr) (arrs : BumpArrs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i8) h.values arrs.values ⋆ array (t := i8) h.mark arrs.mark ⋆
    array (t := i32) h.flags arrs.flags ⋆ array (t := i32) h.level arrs.level ⋆
    array (t := i32) h.reason arrs.reason ⋆ array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
    array (t := i32) h.repr arrs.repr ⋆ array (t := i32) h.arena arrs.arena ⋆
    array (t := i32) h.heap arrs.heap ⋆ array (t := i32) h.pos arrs.pos ⋆
    array (t := i32) h.q_prev arrs.q_prev ⋆ array (t := i32) h.q_next arrs.q_next ⋆
    array (t := i32) h.q_stamp arrs.q_stamp ⋆ array (t := i32) h.wsort arrs.wsort ⋆
    array (t := i32) h.work_stk1 arrs.work_stk1 ⋆ array64 h.score arrs.score ⋆
    array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R

private theorem ba_sw (X Y Z : Mem 64 → Prop) : X ⋆ Y ⋆ Z = X ⋆ Z ⋆ Y := by
  rw [sep_assoc X Y Z, sep_comm Y Z, ← sep_assoc]

private theorem ba_sep_sort (H A RP B QS WS W1 SC SB R0 : Mem 64 → Prop) :
    (H ⋆ A ⋆ RP ⋆ B ⋆ QS ⋆ WS ⋆ W1 ⋆ SC ⋆ SB ⋆ R0) =
      (H ⋆ QS ⋆ W1 ⋆ RP ⋆ WS ⋆ SB ⋆ (A ⋆ B ⋆ SC ⋆ R0)) := by
  rw [ba_sw H A RP, sep_assoc (H ⋆ RP) A B, ba_sw (H ⋆ RP) (A ⋆ B) QS,
    ba_sw (H ⋆ RP ⋆ QS) (A ⋆ B) WS, ba_sw (H ⋆ RP ⋆ QS ⋆ WS) (A ⋆ B) W1,
    sep_assoc (H ⋆ RP ⋆ QS ⋆ WS ⋆ W1) (A ⋆ B) SC,
    ba_sw (H ⋆ RP ⋆ QS ⋆ WS ⋆ W1) (A ⋆ B ⋆ SC) SB,
    sep_assoc (H ⋆ RP ⋆ QS ⋆ WS ⋆ W1 ⋆ SB) (A ⋆ B ⋆ SC) R0,
    ba_sw H RP QS, ba_sw (H ⋆ QS ⋆ RP) WS W1, ba_sw (H ⋆ QS) RP W1]

private theorem ba_sep_mtf (H E V A Q B : Mem 64 → Prop) :
    (H ⋆ E ⋆ V ⋆ A ⋆ Q ⋆ B) = (H ⋆ Q ⋆ V ⋆ (E ⋆ A ⋆ B)) := by
  rw [ba_sw H E V, sep_assoc (H ⋆ V) E A, ba_sw (H ⋆ V) (E ⋆ A) Q,
    sep_assoc (H ⋆ V ⋆ Q) (E ⋆ A) B, ba_sw H V Q]

private theorem ba_sep_bv (H A HP B SC C : Mem 64 → Prop) :
    (H ⋆ A ⋆ HP ⋆ B ⋆ SC ⋆ C) = (H ⋆ HP ⋆ SC ⋆ (A ⋆ B ⋆ C)) := by
  rw [ba_sw H A HP, sep_assoc (H ⋆ HP) A B, ba_sw (H ⋆ HP) (A ⋆ B) SC,
    sep_assoc (H ⋆ HP ⋆ SC) (A ⋆ B) C]

private theorem ba_sep_decay (H A SC C : Mem 64 → Prop) :
    (H ⋆ A ⋆ SC ⋆ C) = (H ⋆ SC ⋆ (A ⋆ C)) := by
  rw [ba_sw H A SC, sep_assoc (H ⋆ SC) A C]

private theorem bumpMem_tiers_eq (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (R : Mem 64 → Prop) :
    (BumpMem hp h ext arrs ⋆ R) =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ BumpArrsRem h arrs R) := by
  dsimp only [BumpMem, BumpArrsRem]; simp only [sep_assoc]

private theorem bumpMem_sort_eq (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (R : Mem 64 → Prop) :
    (BumpMem hp h ext arrs ⋆ R) =
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
        array (t := i32) h.work_stk1 arrs.work_stk1 ⋆ array (t := i32) h.repr arrs.repr ⋆
        array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆
        BumpSortRem hp h ext arrs R) := by
  dsimp only [BumpMem, BumpSortRem]
  have hb := ba_sep_sort (Eq (h.At hp))
    (array64 (hp - 2304#64) ext ⋆ array (t := i8) h.values arrs.values ⋆
      array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits)
    (array (t := i32) h.repr arrs.repr)
    (array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
      array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
      array (t := i32) h.q_next arrs.q_next)
    (array (t := i32) h.q_stamp arrs.q_stamp) (array (t := i32) h.wsort arrs.wsort)
    (array (t := i32) h.work_stk1 arrs.work_stk1) (array64 h.score arrs.score)
    (array (t := i32) h.scratch_buf arrs.scratch_buf) R
  simpa only [sep_assoc] using hb

private theorem bumpMem_mtf_eq (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (R : Mem 64 → Prop) :
    (BumpMem hp h ext arrs ⋆ R) =
      (Eq (h.At hp) ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
        array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
        array (t := i8) h.values arrs.values ⋆ BumpMtfRem hp h ext arrs R) := by
  dsimp only [BumpMem, BumpMtfRem]
  have hb := ba_sep_mtf (Eq (h.At hp)) (array64 (hp - 2304#64) ext)
    (array (t := i8) h.values arrs.values)
    (array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
      array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
      array (t := i32) h.pos arrs.pos)
    (array (t := i32) h.q_prev arrs.q_prev ⋆ array (t := i32) h.q_next arrs.q_next ⋆
      array (t := i32) h.q_stamp arrs.q_stamp)
    (array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
      array64 h.score arrs.score ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)
  simpa only [sep_assoc] using hb

private theorem bumpMem_bv_eq (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (R : Mem 64 → Prop) :
    (BumpMem hp h ext arrs ⋆ R) =
      (Eq (h.At hp) ⋆ array (t := i32) h.heap arrs.heap ⋆
        array (t := i32) h.pos arrs.pos ⋆ array64 h.score arrs.score ⋆
        BumpBvRem hp h ext arrs R) := by
  dsimp only [BumpMem, BumpBvRem]
  have hb := ba_sep_bv (Eq (h.At hp))
    (array64 (hp - 2304#64) ext ⋆ array (t := i8) h.values arrs.values ⋆
      array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
      array (t := i32) h.arena arrs.arena)
    (array (t := i32) h.heap arrs.heap ⋆ array (t := i32) h.pos arrs.pos)
    (array (t := i32) h.q_prev arrs.q_prev ⋆ array (t := i32) h.q_next arrs.q_next ⋆
      array (t := i32) h.q_stamp arrs.q_stamp ⋆ array (t := i32) h.wsort arrs.wsort ⋆
      array (t := i32) h.work_stk1 arrs.work_stk1)
    (array64 h.score arrs.score) (array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)
  simpa only [sep_assoc] using hb

private theorem bumpMem_decay_eq (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (R : Mem 64 → Prop) :
    (BumpMem hp h ext arrs ⋆ R) =
      (Eq (h.At hp) ⋆ array64 h.score arrs.score ⋆ BumpDecayRem hp h ext arrs R) := by
  dsimp only [BumpMem, BumpDecayRem]
  have hb := ba_sep_decay (Eq (h.At hp))
    (array64 (hp - 2304#64) ext ⋆ array (t := i8) h.values arrs.values ⋆
      array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
      array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
      array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
      array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
      array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1)
    (array64 h.score arrs.score) (array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)
  simpa only [sep_assoc] using hb

private theorem bumpMem_congr_cfg {hp : BitVec 64} {h1 h2 : FullHdr} (hfr : BumpHdrFrame h1 h2)
    (ext : List (BitVec 64)) (arrs : BumpArrs) (R : Mem 64 → Prop) :
    (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ BumpArrsRem h1 arrs R) =
      (BumpMem hp h2 ext arrs ⋆ R) := by
  have hcfg := hfr.cfg
  rw [bumpMem_tiers_eq]; dsimp only [BumpArrsRem]
  rw [show h2.values = h1.values from congrArg FullHdrCfg.values hcfg,
    show h2.mark = h1.mark from congrArg FullHdrCfg.mark hcfg,
    show h2.flags = h1.flags from congrArg FullHdrCfg.flags hcfg,
    show h2.level = h1.level from congrArg FullHdrCfg.level hcfg,
    show h2.reason = h1.reason from congrArg FullHdrCfg.reason hcfg,
    show h2.tmp_lits = h1.tmp_lits from congrArg FullHdrCfg.tmp_lits hcfg,
    show h2.repr = h1.repr from congrArg FullHdrCfg.repr hcfg,
    show h2.arena = h1.arena from congrArg FullHdrCfg.arena hcfg,
    show h2.heap = h1.heap from congrArg FullHdrCfg.heap hcfg,
    show h2.pos = h1.pos from congrArg FullHdrCfg.pos hcfg,
    show h2.q_prev = h1.q_prev from congrArg FullHdrCfg.q_prev hcfg,
    show h2.q_next = h1.q_next from congrArg FullHdrCfg.q_next hcfg,
    show h2.q_stamp = h1.q_stamp from congrArg FullHdrCfg.q_stamp hcfg,
    show h2.wsort = h1.wsort from congrArg FullHdrCfg.wsort hcfg,
    show h2.work_stk1 = h1.work_stk1 from congrArg FullHdrCfg.work_stk1 hcfg,
    show h2.score = h1.score from congrArg FullHdrCfg.score hcfg,
    show h2.scratch_buf = h1.scratch_buf from congrArg FullHdrCfg.scratch_buf hcfg]

private theorem bumpMem_mtf_close {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {qp' qn' qs' : List (BitVec 32)} {qf' ql' qcs' qsi' qss' : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((queueHdrSet h qf' ql' qcs' qsi' qss').At hp) ⋆
      array (t := i32) h.q_prev qp' ⋆ array (t := i32) h.q_next qn' ⋆
      array (t := i32) h.q_stamp qs' ⋆ array (t := i8) h.values arrs.values ⋆
      BumpMtfRem hp h ext arrs R) m) :
    (BumpMem hp (queueHdrSet h qf' ql' qcs' qsi' qss') ext
      { arrs with q_prev := qp', q_next := qn', q_stamp := qs' } ⋆ R) m := by
  have hfr := bumpHdrFrame_queueHdrSet h qf' ql' qcs' qsi' qss'
  have hm1 : (Eq ((queueHdrSet h qf' ql' qcs' qsi' qss').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      BumpArrsRem h { arrs with q_prev := qp', q_next := qn', q_stamp := qs' } R) m := by
    have h1 := ba_sep_mtf (Eq ((queueHdrSet h qf' ql' qcs' qsi' qss').At hp))
      (array64 (hp - 2304#64) ext) (array (t := i8) h.values arrs.values)
      (array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
        array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
        array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
        array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
        array (t := i32) h.pos arrs.pos)
      (array (t := i32) h.q_prev qp' ⋆ array (t := i32) h.q_next qn' ⋆
        array (t := i32) h.q_stamp qs')
      (array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
        array64 h.score arrs.score ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)
    dsimp only [BumpArrsRem]; dsimp only [BumpMtfRem] at hm
    have heq : (Eq ((queueHdrSet h qf' ql' qcs' qsi' qss').At hp) ⋆
        array (t := i32) h.q_prev qp' ⋆ array (t := i32) h.q_next qn' ⋆
        array (t := i32) h.q_stamp qs' ⋆ array (t := i8) h.values arrs.values ⋆
        (array64 (hp - 2304#64) ext ⋆ array (t := i8) h.mark arrs.mark ⋆
          array (t := i32) h.flags arrs.flags ⋆ array (t := i32) h.level arrs.level ⋆
          array (t := i32) h.reason arrs.reason ⋆ array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
          array (t := i32) h.repr arrs.repr ⋆ array (t := i32) h.arena arrs.arena ⋆
          array (t := i32) h.heap arrs.heap ⋆ array (t := i32) h.pos arrs.pos ⋆
          array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
          array64 h.score arrs.score ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)) =
        (Eq ((queueHdrSet h qf' ql' qcs' qsi' qss').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          (array (t := i8) h.values arrs.values ⋆ array (t := i8) h.mark arrs.mark ⋆
            array (t := i32) h.flags arrs.flags ⋆ array (t := i32) h.level arrs.level ⋆
            array (t := i32) h.reason arrs.reason ⋆ array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
            array (t := i32) h.repr arrs.repr ⋆ array (t := i32) h.arena arrs.arena ⋆
            array (t := i32) h.heap arrs.heap ⋆ array (t := i32) h.pos arrs.pos ⋆
            array (t := i32) h.q_prev qp' ⋆ array (t := i32) h.q_next qn' ⋆
            array (t := i32) h.q_stamp qs' ⋆ array (t := i32) h.wsort arrs.wsort ⋆
            array (t := i32) h.work_stk1 arrs.work_stk1 ⋆ array64 h.score arrs.score ⋆
            array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)) := by
      simpa only [sep_assoc] using h1.symm
    exact heq ▸ hm
  exact bumpMem_congr_cfg hfr ext _ R ▸ hm1

private theorem bumpMem_bv_close {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {scinc' : BitVec 64} {hp' ps' : List (BitVec 32)} {sc' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_scinc scinc').At hp) ⋆ array (t := i32) h.heap hp' ⋆
      array (t := i32) h.pos ps' ⋆ array64 h.score sc' ⋆ BumpBvRem hp h ext arrs R) m) :
    (BumpMem hp (h.set_scinc scinc') ext { arrs with heap := hp', pos := ps', score := sc' } ⋆ R)
      m := by
  have hfr := bumpHdrFrame_set_scinc h scinc'
  have hm1 : (Eq ((h.set_scinc scinc').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      BumpArrsRem h { arrs with heap := hp', pos := ps', score := sc' } R) m := by
    have h1 := ba_sep_bv (Eq ((h.set_scinc scinc').At hp))
      (array64 (hp - 2304#64) ext ⋆ array (t := i8) h.values arrs.values ⋆
        array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
        array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
        array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
        array (t := i32) h.arena arrs.arena)
      (array (t := i32) h.heap hp' ⋆ array (t := i32) h.pos ps')
      (array (t := i32) h.q_prev arrs.q_prev ⋆ array (t := i32) h.q_next arrs.q_next ⋆
        array (t := i32) h.q_stamp arrs.q_stamp ⋆ array (t := i32) h.wsort arrs.wsort ⋆
        array (t := i32) h.work_stk1 arrs.work_stk1)
      (array64 h.score sc') (array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)
    dsimp only [BumpArrsRem]; dsimp only [BumpBvRem] at hm
    have heq : (Eq ((h.set_scinc scinc').At hp) ⋆ array (t := i32) h.heap hp' ⋆
        array (t := i32) h.pos ps' ⋆ array64 h.score sc' ⋆
        (array64 (hp - 2304#64) ext ⋆ array (t := i8) h.values arrs.values ⋆
          array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
          array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
          array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
          array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
          array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
          array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
          array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)) =
        (Eq ((h.set_scinc scinc').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          (array (t := i8) h.values arrs.values ⋆ array (t := i8) h.mark arrs.mark ⋆
            array (t := i32) h.flags arrs.flags ⋆ array (t := i32) h.level arrs.level ⋆
            array (t := i32) h.reason arrs.reason ⋆ array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
            array (t := i32) h.repr arrs.repr ⋆ array (t := i32) h.arena arrs.arena ⋆
            array (t := i32) h.heap hp' ⋆ array (t := i32) h.pos ps' ⋆
            array (t := i32) h.q_prev arrs.q_prev ⋆ array (t := i32) h.q_next arrs.q_next ⋆
            array (t := i32) h.q_stamp arrs.q_stamp ⋆ array (t := i32) h.wsort arrs.wsort ⋆
            array (t := i32) h.work_stk1 arrs.work_stk1 ⋆ array64 h.score sc' ⋆
            array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)) := by
      simpa only [sep_assoc] using h1.symm
    exact heq ▸ hm
  exact bumpMem_congr_cfg hfr ext _ R ▸ hm1

private theorem bumpMem_decay_close {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {scinc' : BitVec 64} {sc' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_scinc scinc').At hp) ⋆ array64 h.score sc' ⋆
      BumpDecayRem hp h ext arrs R) m) :
    (BumpMem hp (h.set_scinc scinc') ext { arrs with score := sc' } ⋆ R) m := by
  have hfr := bumpHdrFrame_set_scinc h scinc'
  have hm1 : (Eq ((h.set_scinc scinc').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      BumpArrsRem h { arrs with score := sc' } R) m := by
    have h1 := ba_sep_decay (Eq ((h.set_scinc scinc').At hp))
      (array64 (hp - 2304#64) ext ⋆ array (t := i8) h.values arrs.values ⋆
        array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
        array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
        array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
        array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
        array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
        array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
        array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1)
      (array64 h.score sc') (array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)
    dsimp only [BumpArrsRem]; dsimp only [BumpDecayRem] at hm
    have heq : (Eq ((h.set_scinc scinc').At hp) ⋆ array64 h.score sc' ⋆
        (array64 (hp - 2304#64) ext ⋆ array (t := i8) h.values arrs.values ⋆
          array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
          array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
          array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
          array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
          array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
          array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
          array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
          array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)) =
        (Eq ((h.set_scinc scinc').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          (array (t := i8) h.values arrs.values ⋆ array (t := i8) h.mark arrs.mark ⋆
            array (t := i32) h.flags arrs.flags ⋆ array (t := i32) h.level arrs.level ⋆
            array (t := i32) h.reason arrs.reason ⋆ array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
            array (t := i32) h.repr arrs.repr ⋆ array (t := i32) h.arena arrs.arena ⋆
            array (t := i32) h.heap arrs.heap ⋆ array (t := i32) h.pos arrs.pos ⋆
            array (t := i32) h.q_prev arrs.q_prev ⋆ array (t := i32) h.q_next arrs.q_next ⋆
            array (t := i32) h.q_stamp arrs.q_stamp ⋆ array (t := i32) h.wsort arrs.wsort ⋆
            array (t := i32) h.work_stk1 arrs.work_stk1 ⋆ array64 h.score sc' ⋆
            array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)) := by
      simpa only [sep_assoc] using h1.symm
    exact heq ▸ hm
  exact bumpMem_congr_cfg hfr ext _ R ▸ hm1

section Kit
variable {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64} {h : FullHdr}
  {ext : List (BitVec 64)} {arrs : BumpArrs} {R : Mem 64 → Prop} {m : Mem 64}

private theorem ba_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ba_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ba_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])

private theorem ba_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem ba_ld_l4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v :=
  ba_ld_l hm fun h1 => ba_ld_l h1 fun h2 => ba_ld_l h2 fun h3 => ba_ld_l h3 hl
private theorem ba_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem ba_hdr_ld_base {h0 : FullHdr} {val : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1

private theorem ba_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (BumpMem hp h ext arrs ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (ba_ld_l4 hm fun h1 => ba_ld_l4 h1 fun h2 =>
    ba_ld_l4 h2 fun h3 => ba_ld_l4 h3 fun h4 => ba_ld_l h4 fun h5 => ba_ld_l h5 fun h6 =>
      ba_ld_l h6 fun h7 => ba_hdr_ld_base hoff hs h7) hk
private theorem ba_ld_ws1 {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : (BumpMem hp h ext arrs ⋆ R) m) (hn : idx.toNat = n) (hi : n < arrs.work_stk1.length)
    (hk : wp Γ Q X (k (arrs.work_stk1[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.work_stk1, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (ba_addr4 hn ▸ ba_ld_l hm fun h1 => ba_ld_l h1 fun h2 => ba_ld_l h2 fun h3 =>
      ba_arr_r (by decide) hi h3) hk
private theorem ba_ld_fl {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : (BumpMem hp h ext arrs ⋆ R) m) (hn : idx.toNat = n) (hi : n < arrs.flags.length)
    (hk : wp Γ Q X (k (arrs.flags[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.flags, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (ba_addr4 hn ▸ ba_ld_l4 hm fun h1 => ba_ld_l4 h1 fun h2 => ba_ld_l4 h2 fun h3 =>
      ba_ld_l h3 fun h4 => ba_ld_l h4 fun h5 => ba_ld_l h5 fun h6 =>
        ba_arr_r (by decide) hi h6) hk

private theorem ba_jnz_ult {a b : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem ba_jnz_ule {a b : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : a.toNat ≤ b.toNat → wp Γ Q X e1 m) (h2 : b.toNat < a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ule] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.lt_of_not_ge (by rw [BitVec.ule] at h; exact of_decide_eq_false h)))
private theorem ba_jnz_eq0 {a : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : a = 0#64 → wp Γ Q X e1 m) (h2 : a ≠ 0#64 → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var a, .imm 0#64, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun h => h1 (by simpa using h))
    (fun h => h2 (by simpa using h))
private theorem ba_jnz_ne0 {a : BitVec 64} {e1 e2 : Expr Val Cont []}
    (h1 : a ≠ 0#64 → wp Γ Q X e1 m) (h2 : a = 0#64 → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var a, .imm 0#64, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun h => h1 (by simpa using h))
    (fun h => h2 (by simpa using h))
private theorem ba_jnz_and1_ne0 {a : BitVec 32} {e1 e2 : Expr Val Cont []}
    (h1 : wp Γ Q X e1 m) (h2 : wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var a, .imm 1#32, ())) fun p =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p.1, .imm 0#32, ())) fun q =>
      .jnz (.var q.1) e1 e2) m :=
  head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => h1) (fun _ => h2)

end Kit

/-! ## 1. Pure Bridge & `Tiers` Call-Spec Helpers -/

private theorem bumpPhase1BridgeW_self {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    (hW2b_refl : ∀ ext, W2b ext ext) (allow_reasons : Bool) {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {arrs : BumpArrs} {R : Mem 64 → Prop}
    (hpre : BumpAnalyzedPre allow_reasons hp h ext arrs) :
    BumpPhase1BridgeW W2b allow_reasons hp h ext arrs R h ext arrs R :=
  { hdr := BumpHdrFrame.refl h
    m6 := hpre.m6
    ext_w2a := m6ExtW2aRelW_refl hW2b_refl ext
    values_eq := rfl
    flags_eq := rfl
    level_eq := rfl
    reason_eq := rfl
    tmp_lits_eq := rfl
    arena_eq := rfl
    cov_pres := id
    no_reasons := fun _ => ⟨rfl, rfl, rfl, rfl⟩ }

private theorem bumpAnalyzedPostW_self {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    (hW2b_refl : ∀ ext, W2b ext ext) (allow_reasons : Bool) {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {arrs : BumpArrs}
    (hpre : BumpAnalyzedPre allow_reasons hp h ext arrs) :
    BumpAnalyzedPostW W2b allow_reasons hp h h ext ext arrs arrs :=
  { hdr := BumpHdrFrame.refl h
    m6 := hpre.m6
    ext_w2a := m6ExtW2aRelW_refl hW2b_refl ext
    lengths := hpre.lengths
    values_eq := rfl
    flags_eq := rfl
    level_eq := rfl
    reason_eq := rfl
    tmp_lits_eq := rfl
    arena_eq := rfl
    cov_pres := id
    no_reasons := fun harf => ⟨rfl, rfl, rfl, fun k hk => by
      have hm := hpre.mode; simp only [BumpAnalyzedModePre, harf] at hm; exact hm.2 k hk⟩ }

private theorem tiersCall_of_delaying {Γ : Env} {R0 : Mem 64 → Prop}
    (hDel : Γ.Has "kissat_delaying" delayingSpec) :
    Γ.Has "kissat_delaying" (BumpTiersCallSpec [i64] [.bool] (fun _ _ _ R1 => R1 = R0)) := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hm6, hl, rfl, hm, hQ⟩
  refine hDel (hp, id, ()) m Q X ⟨h, ext, BumpArrsRem h arrs R, hm6,
    bumpMem_tiers_eq hp h ext arrs R ▸ hm, fun res ext' m' hm6' hw' hm' => ?_⟩
  exact hQ (res, ()) h ext' arrs R m'
    ⟨BumpHdrFrame.refl h, rfl, hm6', hw', hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ((bumpMem_tiers_eq hp h ext' arrs R).symm ▸ hm')

private theorem tiersCall_of_drAllow {Γ : Env} {R0 : Mem 64 → Prop}
    (hDr : Γ.Has "kissat_decision_rate_allow" decisionRateAllowSpec) :
    Γ.Has "kissat_decision_rate_allow"
      (BumpTiersCallSpec [] [.bool] (fun _ _ _ R1 => R1 = R0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hm6, hl, rfl, hm, hQ⟩
  refine hDr (hp, ()) m Q X ⟨h, ext, BumpArrsRem h arrs R, hm6,
    bumpMem_tiers_eq hp h ext arrs R ▸ hm, fun res ext' m' hm6' _ hext' hm' => ?_⟩
  exact hQ (res, ()) h ext' arrs R m'
    ⟨BumpHdrFrame.refl h, rfl, hm6',
      fun hi => ⟨hext' hi ▸ hi, hext' hi ▸ (m6ExtW2aRel_refl ext hi).2⟩,
      hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ((bumpMem_tiers_eq hp h ext' arrs R).symm ▸ hm')

private theorem tiersCall_of_bumpDelay {Γ : Env} {R0 : Mem 64 → Prop}
    (hBumpD : Γ.Has "kissat_bump_delay" bumpDelaySpec) :
    Γ.Has "kissat_bump_delay" (BumpTiersCallSpec [i64] [] (fun _ _ _ R1 => R1 = R0)) := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hm6, hl, rfl, hm, hQ⟩
  refine hBumpD (hp, id, ()) m Q X ⟨h, ext, BumpArrsRem h arrs R, hm6,
    bumpMem_tiers_eq hp h ext arrs R ▸ hm, fun ext' m' hm6' hw' hm' => ?_⟩
  exact hQ () h ext' arrs R m'
    ⟨BumpHdrFrame.refl h, rfl, hm6', hw', hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ((bumpMem_tiers_eq hp h ext' arrs R).symm ▸ hm')

private theorem tiersCall_of_reduceDelay {Γ : Env} {R0 : Mem 64 → Prop}
    (hRedD : Γ.Has "kissat_reduce_delay" reduceDelaySpec) :
    Γ.Has "kissat_reduce_delay" (BumpTiersCallSpec [i64] [] (fun _ _ _ R1 => R1 = R0)) := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hm6, hl, rfl, hm, hQ⟩
  refine hRedD (hp, id, ()) m Q X ⟨h, ext, BumpArrsRem h arrs R, hm6,
    bumpMem_tiers_eq hp h ext arrs R ▸ hm, fun ext' m' hm6' hw' hm' => ?_⟩
  exact hQ () h ext' arrs R m'
    ⟨BumpHdrFrame.refl h, rfl, hm6', hw', hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ((bumpMem_tiers_eq hp h ext' arrs R).symm ▸ hm')

private theorem ba_lt61 {n m : Nat} (heq : n = m) (hm : m < 2 * dimacsBound) : n < 2 ^ 61 :=
  heq ▸ Nat.lt_trans hm (by decide)

private theorem ba_lt62 {n m : Nat} (heq : n = m) (hm : m < 2 * dimacsBound) : n < 2 ^ 62 :=
  heq ▸ Nat.lt_trans hm (by decide)

private theorem ba_mul2_lt62 {n m : Nat} (heq : n = 2 * m) (hm : m < 2 * dimacsBound) :
    n < 2 ^ 62 :=
  heq ▸ Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hm (by decide)) (by decide)

/-! ## 2. Framed & Top-Level `kissat_bump_analyzed` WP Soundness Proofs -/

/-- Framed WP soundness proof for `kissat_bump_analyzed`, parameterized over `W2b`, caller `P` on
`Tiers`, and Phase-2 bump calls so `Proof.Bump.Shim` can adapt legacy `FullMem`/`FullM6HdrMem`. -/
public theorem kissat_bump_analyzed_wp_framed (Γ : Env)
    (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (hW2b_refl : ∀ ext, W2b ext ext)
    (hW2b_trans : ∀ {e1 e2 e3}, W2b e1 e2 → W2b e2 e3 → W2b e1 e3)
    (P : BitVec 64 → FullHdr → BumpArrs → (Mem 64 → Prop) → Prop)
    (P_p2 : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (P_sort : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → (Mem 64 → Prop) → Prop)
    (P_mtf : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 8) → (Mem 64 → Prop) → Prop)
    (P_bv : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 64) →
      (Mem 64 → Prop) → Prop)
    (P_dec : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (hP_upd : ∀ {hp : BitVec 64} {h h1 : FullHdr} {arrs : BumpArrs} {R : Mem 64 → Prop}
      {mrk1 : List (BitVec 8)} {ws1 : List (BitVec 32)},
      BumpLengthsOk h arrs → P hp h arrs R → BumpHdrFrame h h1 →
      h1.min_clr_len.toNat ≤ h.cur_vars.toNat → mrk1.length = h.max_vars.toNat →
      ws1.length = 2 * h.max_vars.toNat → P hp h1 { arrs with mark := mrk1, work_stk1 := ws1 } R)
    (hP_p2 : ∀ {hp : BitVec 64} {h1 : FullHdr} {arrs1 : BumpArrs} {R1 : Mem 64 → Prop},
      BumpLengthsOk h1 arrs1 → P hp h1 arrs1 R1 → P_p2 hp h1 R1)
    (hP2_step : ∀ {hp0 : BitVec 64} {ha hb : FullHdr} {Ra : Mem 64 → Prop},
      BumpHdrFrame ha hb → hb.min_clr_len = ha.min_clr_len → P_p2 hp0 ha Ra → P_p2 hp0 hb Ra)
    (hP_sort : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_sort hp0 h0 arrs0.q_stamp arrs0.work_stk1 arrs0.repr arrs0.wsort arrs0.scratch_buf
        (BumpSortRem hp0 h0 ext0 arrs0 R0))
    (hP_mtf : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_mtf hp0 h0 arrs0.q_prev arrs0.q_next arrs0.q_stamp arrs0.values
        (BumpMtfRem hp0 h0 ext0 arrs0 R0))
    (hP_bv : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_bv hp0 h0 arrs0.heap arrs0.pos arrs0.score (BumpBvRem hp0 h0 ext0 arrs0 R0))
    (hP_dec : ∀ (hp0 : BitVec 64) (h0 : FullHdr) (ext0 : List (BitVec 64))
      (arrs0 : BumpArrs) (R0 : Mem 64 → Prop),
      BumpLengthsOk h0 arrs0 → M6Geom hp0 ext0 → P_p2 hp0 h0 R0 →
      P_dec hp0 h0 arrs0.score (BumpDecayRem hp0 h0 ext0 arrs0 R0))
    (hDel : Γ.Has "kissat_delaying" (BumpTiersCallSpecW W2b [i64] [.bool] P))
    (hDr : Γ.Has "kissat_decision_rate_allow" (BumpTiersCallSpecW W2b [] [.bool] P))
    (hBumpD : Γ.Has "kissat_bump_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hRedD : Γ.Has "kissat_reduce_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hSort : Γ.Has "kissat_sort_bump_queue" (SortBumpQueueSpecWith P_sort))
    (hMtf : Γ.Has "kissat_move_to_front" (MoveToFrontSpecWith P_mtf))
    (hBumpVar : Γ.Has "kissat_bump_variable" (BumpVariableSpecWith P_bv))
    (hDecay : Γ.Has "kissat_bump_score_increment" (BumpScoreCallSpecWith P_dec))
    {hp : BitVec 64} {allow_reasons : Bool} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hpre : BumpAnalyzedPre allow_reasons hp h ext arrs) (hP : P hp h arrs R)
    (hm : (BumpMem hp h ext arrs ⋆ R) m)
    (hQ : ∀ (h1 : FullHdr) (ext1 : List (BitVec 64)) (arrs1 : BumpArrs) (R1 : Mem 64 → Prop)
      (h' : FullHdr) (ext' : List (BitVec 64)) (arrs' : BumpArrs) (m' : Mem 64),
      P hp h1 arrs1 R1 →
      BumpAnalyzedPostW W2b allow_reasons hp h1 h' ext1 ext' arrs1 arrs' →
      BumpAnalyzedPostW W2b allow_reasons hp h h' ext ext' arrs arrs' →
      (BumpMem hp h' ext' arrs' ⋆ R1) m' → Q () m') :
    Func.wp Γ kissat_bump_analyzed_body (hp, allow_reasons, ()) m Q X := by
  show wp Γ Q X (@kissat_bump_analyzed_body Val Cont (hp, allow_reasons, ())) m
  refine ba_ld_hdr (by decide) h.slice_probing hm <| ba_jnz_ne0 (fun _ => head_wp_ret rfl
    (let hps := bumpAnalyzedPostW_self hW2b_refl allow_reasons hpre
     hQ h ext arrs R h ext arrs m hP hps hps hm)) fun _ => ?_
  refine ba_ld_hdr (by decide) h.slice_work_stk1 hm <|
    ba_ld_hdr (by decide) h.slice_level hm <| ba_ld_hdr (by decide) h.slice_reason hm <|
    ba_ld_hdr (by decide) h.slice_tmp_lits hm <| ba_ld_hdr (by decide) h.slice_arena hm <|
    ba_ld_hdr (by decide) h.slice_flags hm <| ba_ld_hdr (by decide) h.slice_mark hm <|
    ba_ld_hdr (by decide) h.slice_cur_vars hm <| ba_ld_hdr (by decide) h.slice_min_clr_len hm ?_
  refine wp_join_group (ts := [])
    (fun _ m1 => ∃ (h1 : FullHdr) (ext1 : List (BitVec 64)) (arrs1 : BumpArrs) (R1 : Mem 64 → Prop),
      BumpPhase1BridgeW W2b allow_reasons hp h ext arrs R h1 ext1 arrs1 R1 ∧
      BumpAnalyzedPre allow_reasons hp h1 ext1 arrs1 ∧ P hp h1 arrs1 R1 ∧
      (BumpMem hp h1 ext1 arrs1 ⋆ R1) m1) ?_ fun _ hJs => ?_
  · rintro _ _ m1 ⟨h1, ext1, arrs1, R1, hbr1, hpre1, hP1, hm1⟩
    rw [Blocks.get_here]; dsimp only
    have hl1 := hpre1.lengths; have hp1 := bumpPhase1PostW_self hW2b_refl allow_reasons hpre1
    have hP2 := hP_p2 hl1 hP1
    have hfl1 : h.flags = h1.flags := (congrArg FullHdrCfg.flags hbr1.hdr.cfg).symm
    have hws1 : h.work_stk1 = h1.work_stk1 := (congrArg FullHdrCfg.work_stk1 hbr1.hdr.cfg).symm
    have hcv1 : h.cur_vars = h1.cur_vars :=
      (congrArg BumpCoreHdrExceptMcl.cur_vars hbr1.hdr.core).symm
    have hmcl_le1 : h1.min_clr_len.toNat ≤ h1.max_vars.toNat :=
      Nat.le_trans hp1.mcl_le hl1.cur_vars_le
    have hQ1 : ∀ h' ext' arrs' m', BumpAnalyzedPostW W2b allow_reasons hp h1 h' ext1 ext' arrs1
        arrs' → (BumpMem hp h' ext' arrs' ⋆ R1) m' → Q () m' := fun h' ext' arrs' m' hp2 hm' =>
      hQ h1 ext1 arrs1 R1 h' ext' arrs' m' hP1 hp2
        (@bumpAnalyzedPostW_comp_bridge W2b (fun {_ _ _} => hW2b_trans)
          allow_reasons hp h h1 h' ext ext1 ext' arrs arrs1 arrs' R R1 hbr1 hp2) hm'
    refine ba_ld_hdr (by decide) h1.slice_min_clr_len hm1 <|
      wp_join_group (ts := []) (fun _ m_end => Q () m_end)
        (fun _ _ m_end hq => by rw [Blocks.get_here]; exact head_wp_ret rfl hq) fun _ hJret => ?_
    refine ba_ld_hdr (by decide) h1.slice_stable hm1 <| ba_jnz_eq0 (fun _ => ?_) fun _ => ?_
    · refine wp_join_group (ts := [])
        (fun _ m2 => ∃ ws2 rp2 ws_arr2 sb2,
          ws2.length = arrs1.work_stk1.length ∧ rp2.length = arrs1.repr.length ∧
          ws_arr2.length = arrs1.wsort.length ∧ sb2.length = arrs1.scratch_buf.length ∧
          (∀ k < h1.min_clr_len.toNat, (ws2[k]?.getD 0#32).toNat < h1.cur_vars.toNat) ∧
          (BumpMarksCov h1 arrs1.mark arrs1.work_stk1 → BumpMarksCov h1 arrs1.mark ws2) ∧
          (BumpMem hp h1 ext1
            { arrs1 with
              repr := rp2, wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } ⋆ R1) m2) ?_
        fun _ hJmtf => ?_
      · rintro _ _ m2 ⟨ws2, rp2, ws_arr2, sb2, hws2l, hrp2l, hwsal, hsb2l, hws2c, hcov2, hm2⟩
        rw [Blocks.get_here]; dsimp only
        refine wp_loop_inv (ts := [i64])
          (fun x m3 => ∃ (h3 : FullHdr) (qp3 qn3 qs3 : List (BitVec 32)),
            BumpHdrFrame h1 h3 ∧ h3.min_clr_len = h1.min_clr_len ∧
            x.1.toNat ≤ h1.min_clr_len.toNat ∧ qp3.length = arrs1.q_prev.length ∧
            qn3.length = arrs1.q_next.length ∧ qs3.length = arrs1.q_stamp.length ∧
            (BumpMem hp h3 ext1
              { arrs1 with
                repr := rp2, q_prev := qp3, q_next := qn3, q_stamp := qs3,
                wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } ⋆ R1) m3)
          (fun x _ => h1.min_clr_len.toNat - x.1.toNat)
          (fun _ hJk => head_wp_jump rfl rfl (hJk (0#64, ()) m2
            ⟨h1, arrs1.q_prev, arrs1.q_next, arrs1.q_stamp, BumpHdrFrame.refl h1, rfl,
              Nat.zero_le _, rfl, rfl, rfl, hm2⟩))
          fun _ ⟨k, ⟨⟩⟩ m3 ⟨h3, qp3, qn3, qs3, hfr13, hmcl3, _, hqp3, hqn3, hqs3, hm3⟩ ihk => ?_
        rw [Blocks.get_here]; dsimp only
        have hcv3 : h3.cur_vars = h1.cur_vars :=
          congrArg BumpCoreHdrExceptMcl.cur_vars hfr13.core
        have hmv3 : h3.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hfr13.cfg
        have hfl3 : h.flags = h3.flags := hfl1.trans (congrArg FullHdrCfg.flags hfr13.cfg).symm
        have hws3 : h.work_stk1 = h3.work_stk1 :=
          hws1.trans (congrArg FullHdrCfg.work_stk1 hfr13.cfg).symm
        refine ba_jnz_ult (fun hk_lt => ?_) fun _ => head_wp_jump rfl rfl (hJret () m3
          (hQ1 h3 ext1
            { arrs1 with
              repr := rp2, q_prev := qp3, q_next := qn3, q_stamp := qs3,
              wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } m3
            (bumpAnalyzedPostW_of_mtf hl1 hp1 hfr13 hmcl3 hws2l hrp2l hwsal hsb2l hqp3 hqn3 hqs3
              (fun hc => bumpMarksCov_congr_hdr hcv3 hmv3 hmcl3 (hcov2 hc))
              fun j hj => hcv3 ▸ hws2c j (hmcl3 ▸ hj)) hm3))
        have hk_ws2 : k.toNat < ws2.length :=
          hws2l.symm ▸ hl1.work_stk1_len.symm ▸ Nat.lt_of_lt_of_le hk_lt
            (Nat.le_trans hmcl_le1 (Nat.le_mul_of_pos_left _ (by decide)))
        have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
          ba_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt) h1.min_clr_len.isLt)
        rw [hws3]
        refine ba_ld_ws1 hm3 rfl hk_ws2 ?_
        let bv := ws2[k.toNat]'hk_ws2
        refine wp_join_group (ts := [])
          (fun _ m4 => ∃ (h4 : FullHdr) (qp4 qn4 qs4 : List (BitVec 32)),
            BumpHdrFrame h1 h4 ∧ h4.min_clr_len = h1.min_clr_len ∧
            qp4.length = arrs1.q_prev.length ∧ qn4.length = arrs1.q_next.length ∧
            qs4.length = arrs1.q_stamp.length ∧
            (BumpMem hp h4 ext1
              { arrs1 with
                repr := rp2, q_prev := qp4, q_next := qn4, q_stamp := qs4,
                wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } ⋆ R1) m4)
          (fun _ _ m4 ⟨h4, qp4, qn4, qs4, hfr14, hmcl4, hqp4, hqn4, hqs4, hm4⟩ => by
            rw [Blocks.get_here]
            exact head_wp_add rfl rfl <| head_wp_jump rfl rfl
              (ihk (k + 1#64, ()) m4 (hk1 ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
                ⟨h4, qp4, qn4, qs4, hfr14, hmcl4, hk1 ▸ Nat.succ_le_of_lt hk_lt,
                  hqp4, hqn4, hqs4, hm4⟩)) fun Jk1 hJk1 => ?_
        have hskip : wp Γ Q X (.jump Jk1 ()) m3 := head_wp_jump rfl rfl
          (hJk1 () m3 ⟨h3, qp3, qn3, qs3, hfr13, hmcl3, hqp3, hqn3, hqs3, hm3⟩)
        refine head_wp_zext rfl (by decide) <| ba_jnz_ult (fun hbv_lt => ?_) (fun _ => hskip)
        rw [ba_z64, hcv1] at hbv_lt
        have hbv_fl : bv.toNat < arrs1.flags.length :=
          hl1.flags_len.symm ▸ Nat.lt_of_lt_of_le hbv_lt hl1.cur_vars_le
        rw [hfl3]
        refine head_wp_zext rfl (by decide) <| ba_ld_fl hm3 (ba_z64 bv) hbv_fl <|
          ba_jnz_and1_ne0 ?_ hskip
        let arrs3 : BumpArrs :=
          { arrs1 with
            repr := rp2, q_prev := qp3, q_next := qn3, q_stamp := qs3,
            wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 }
        have hl3 : BumpLengthsOk h3 arrs3 :=
          { bumpLengthsOk_congr_hdr hl1 hfr13 (hmcl3.symm ▸ hmv3.symm ▸ hmcl_le1) with
            repr_len := hmv3.symm ▸ hrp2l.symm ▸ hl1.repr_len
            q_prev_len := hmv3.symm ▸ hqp3.symm ▸ hl1.q_prev_len
            q_next_len := hmv3.symm ▸ hqn3.symm ▸ hl1.q_next_len
            q_stamp_len := hmv3.symm ▸ hqs3.symm ▸ hl1.q_stamp_len
            wsort_len := hmv3.symm ▸ hwsal.symm ▸ hl1.wsort_len
            work_stk1_len := hmv3.symm ▸ hws2l.symm ▸ hl1.work_stk1_len
            scratch_buf_len :=
              (show h3.scratch_cap = h1.scratch_cap from
                congrArg FullHdrCfg.scratch_cap hfr13.cfg).symm ▸ hsb2l.symm ▸
                hl1.scratch_buf_len }
        refine head_wp_call rfl <| hMtf (hp, bv, ()) m3 _ X ⟨h3, qp3, qn3, qs3, arrs1.values,
          BumpMtfRem hp h3 ext1 arrs3 R1,
          { cur_vars_le_qp := hcv3.symm ▸ hqp3.symm ▸ hl1.q_prev_len.symm ▸ hl1.cur_vars_le
            cur_vars_le_qn := hcv3.symm ▸ hqn3.symm ▸ hl1.q_next_len.symm ▸ hl1.cur_vars_le
            cur_vars_le_qs := hcv3.symm ▸ hqs3.symm ▸ hl1.q_stamp_len.symm ▸ hl1.cur_vars_le
            cur_vars2_le_vals :=
              hcv3.symm ▸ hl1.values_len.symm ▸ Nat.mul_le_mul_left 2 hl1.cur_vars_le
            qp_lt := ba_lt62 (hqp3.trans hl1.q_prev_len) hl1.max_vars_lt
            qn_lt := ba_lt62 (hqn3.trans hl1.q_next_len) hl1.max_vars_lt
            qs_lt := ba_lt62 (hqs3.trans hl1.q_stamp_len) hl1.max_vars_lt
            vals_lt := Nat.lt_trans (ba_mul2_lt62 hl1.values_len hl1.max_vars_lt) (by decide) },
          hP_mtf hp h3 ext1 arrs3 R1 hl3 hp1.m6 (hP2_step hfr13 hmcl3 hP2),
          bumpMem_mtf_eq hp h3 ext1 arrs3 R1 ▸ hm3,
          fun qp4 qn4 qs4 qf4 ql4 qcs4 qsi4 qss4 m4 hqp4 hqn4 hqs4 hm4' =>
            head_wp_jump rfl rfl (hJk1 () m4 ⟨_, qp4, qn4, qs4,
              BumpHdrFrame.trans hfr13 (bumpHdrFrame_queueHdrSet h3 qf4 ql4 qcs4 qsi4 qss4),
              hmcl3, hqp4.trans hqp3, hqn4.trans hqn3, hqs4.trans hqs3,
              bumpMem_mtf_close (arrs := arrs3) hm4'⟩)⟩
      · refine ba_jnz_ule (fun _ => ?_) fun hgt =>
          False.elim (Nat.not_lt_of_ge (hcv1.symm ▸ hp1.mcl_le) hgt)
        have hsb_pre : SortBumpQueuePre h1 arrs1.q_stamp arrs1.work_stk1 arrs1.repr arrs1.wsort
            arrs1.scratch_buf h1.min_clr_len :=
          { n_le_cv := hp1.mcl_le
            cv_le_qs := hl1.q_stamp_len.symm ▸ hl1.cur_vars_le
            n_le_ana := hl1.work_stk1_len.symm ▸
              Nat.le_trans hmcl_le1 (Nat.le_mul_of_pos_left _ (by decide))
            n2_le_rp := hl1.repr_len.symm ▸ Nat.mul_le_mul_left 2 hmcl_le1
            rp_even := hl1.repr_len.symm ▸ Nat.mul_mod_right 2 _
            n2_le_ws := hl1.wsort_len.symm ▸ Nat.mul_le_mul_left 2 hmcl_le1
            ws_even := hl1.wsort_len.symm ▸ Nat.mul_mod_right 2 _
            scap_le_sb := hl1.scratch_buf_len.symm ▸ Nat.le_refl _
            qs_lt := ba_lt62 hl1.q_stamp_len hl1.max_vars_lt
            ana_lt := ba_mul2_lt62 hl1.work_stk1_len hl1.max_vars_lt
            rp_lt := ba_mul2_lt62 hl1.repr_len hl1.max_vars_lt
            ws_lt := ba_mul2_lt62 hl1.wsort_len hl1.max_vars_lt
            sb_lt := hl1.scratch_buf_len.symm ▸ Nat.lt_trans hl1.scratch_cap_lt (by decide)
            n_lt32 := Nat.lt_of_le_of_lt hmcl_le1 (Nat.lt_trans hl1.max_vars_lt (by decide))
            cov := hp1.ws1_cov }
        refine head_wp_call rfl <| hSort (hp, h1.min_clr_len, ()) m1 _ X
          ⟨h1, arrs1.q_stamp, arrs1.work_stk1, arrs1.repr, arrs1.wsort, arrs1.scratch_buf,
            BumpSortRem hp h1 ext1 arrs1 R1, hsb_pre, hP_sort hp h1 ext1 arrs1 R1 hl1 hp1.m6 hP2,
            bumpMem_sort_eq hp h1 ext1 arrs1 R1 ▸ hm1, fun ws2 rp2 ws_arr2 sb2 m2 hpost hm2' =>
              head_wp_jump rfl rfl (hJmtf () m2 ⟨ws2, rp2, ws_arr2, sb2, hpost.ana_len,
                hpost.rp_len, hpost.ws_len, hpost.sb_len, hpost.cov,
                fun hc0 => bumpMarksCov_sort hl1.work_stk1_len
                  (hpost.ana_len.trans hl1.work_stk1_len) hl1.cur_vars_le hc0 hpost.perm hpost.cov,
                (bumpMem_sort_eq hp h1 ext1
                  { arrs1 with
                    repr := rp2, wsort := ws_arr2, work_stk1 := ws2, scratch_buf := sb2 } R1).symm ▸
                  hm2'⟩)⟩
    · refine wp_loop_inv (ts := [i64])
        (fun x m2 => ∃ (h2 : FullHdr) (hp2 ps2 : List (BitVec 32)) (sc2 : List (BitVec 64)),
          BumpHdrFrame h1 h2 ∧ h2.min_clr_len = h1.min_clr_len ∧
          x.1.toNat ≤ h1.min_clr_len.toNat ∧ hp2.length = arrs1.heap.length ∧
          ps2.length = arrs1.pos.length ∧ sc2.length = arrs1.score.length ∧
          (BumpMem hp h2 ext1 { arrs1 with heap := hp2, pos := ps2, score := sc2 } ⋆ R1) m2)
        (fun x _ => h1.min_clr_len.toNat - x.1.toNat)
        (fun _ hJk => head_wp_jump rfl rfl (hJk (0#64, ()) m1
          ⟨h1, arrs1.heap, arrs1.pos, arrs1.score, BumpHdrFrame.refl h1, rfl,
            Nat.zero_le _, rfl, rfl, rfl, hm1⟩))
        fun _ ⟨k, ⟨⟩⟩ m2 ⟨h2, hp2, ps2, sc2, hfr12, hmcl2, _, hhp2, hps2, hsc2, hm2⟩ ihk => ?_
      rw [Blocks.get_here]; dsimp only
      have hcv2 : h2.cur_vars = h1.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hfr12.core
      have hmv2 : h2.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hfr12.cfg
      have hfl2 : h.flags = h2.flags := hfl1.trans (congrArg FullHdrCfg.flags hfr12.cfg).symm
      have hws2 : h.work_stk1 = h2.work_stk1 :=
        hws1.trans (congrArg FullHdrCfg.work_stk1 hfr12.cfg).symm
      let arrs2 : BumpArrs := { arrs1 with heap := hp2, pos := ps2, score := sc2 }
      have hl2 : BumpLengthsOk h2 arrs2 :=
        { bumpLengthsOk_congr_hdr hl1 hfr12 (hmcl2.symm ▸ hmv2.symm ▸ hmcl_le1) with
          heap_len_arr := hmv2.symm ▸ hhp2.symm ▸ hl1.heap_len_arr
          pos_len := hmv2.symm ▸ hps2.symm ▸ hl1.pos_len
          score_len := hmv2.symm ▸ hsc2.symm ▸ hl1.score_len }
      have hP2_cur := hP2_step hfr12 hmcl2 hP2
      refine ba_jnz_ult (fun hk_lt => ?_) fun _ =>
        head_wp_call rfl <| hDecay (hp, ()) m2 _ X ⟨h2, sc2,
          BumpDecayRem hp h2 ext1 arrs2 R1,
          { cur_vars_le := hcv2.symm ▸ hsc2.symm ▸ hl1.score_len.symm ▸ hl1.cur_vars_le
            sc_lt := ba_lt61 (hsc2.trans hl1.score_len) hl1.max_vars_lt },
          hP_dec hp h2 ext1 arrs2 R1 hl2 hp1.m6 hP2_cur, bumpMem_decay_eq hp h2 ext1 arrs2 R1 ▸ hm2,
          fun scinc3 sc3 m3 hsc3 hm3' => head_wp_jump rfl rfl (hJret () m3
            (hQ1 (h2.set_scinc scinc3) ext1
              { arrs1 with heap := hp2, pos := ps2, score := sc3 } m3
              (bumpAnalyzedPostW_of_vsids hl1 hp1
                (BumpHdrFrame.trans hfr12 (bumpHdrFrame_set_scinc h2 scinc3)) hmcl2 hhp2 hps2
                (hsc3.trans hsc2)) (bumpMem_decay_close (arrs := arrs2) hm3')))⟩
      have hk_ws1 : k.toNat < arrs1.work_stk1.length :=
        hl1.work_stk1_len.symm ▸ Nat.lt_of_lt_of_le hk_lt
          (Nat.le_trans hmcl_le1 (Nat.le_mul_of_pos_left _ (by decide)))
      have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
        ba_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt) h1.min_clr_len.isLt)
      rw [hws2]
      refine ba_ld_ws1 hm2 rfl hk_ws1 ?_
      let bv := arrs1.work_stk1[k.toNat]'hk_ws1
      refine wp_join_group (ts := [])
        (fun _ m3 => ∃ (h3 : FullHdr) (hp3 ps3 : List (BitVec 32)) (sc3 : List (BitVec 64)),
          BumpHdrFrame h1 h3 ∧ h3.min_clr_len = h1.min_clr_len ∧
          hp3.length = arrs1.heap.length ∧ ps3.length = arrs1.pos.length ∧
          sc3.length = arrs1.score.length ∧
          (BumpMem hp h3 ext1 { arrs1 with heap := hp3, pos := ps3, score := sc3 } ⋆ R1) m3)
        (fun _ _ m3 ⟨h3, hp3, ps3, sc3, hfr13, hmcl3, hhp3, hps3, hsc3, hm3⟩ => by
          rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl
            (ihk (k + 1#64, ()) m3 (hk1 ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
              ⟨h3, hp3, ps3, sc3, hfr13, hmcl3, hk1 ▸ Nat.succ_le_of_lt hk_lt,
                hhp3, hps3, hsc3, hm3⟩)) fun Jk1 hJk1 => ?_
      have hskip : wp Γ Q X (.jump Jk1 ()) m2 := head_wp_jump rfl rfl
        (hJk1 () m2 ⟨h2, hp2, ps2, sc2, hfr12, hmcl2, hhp2, hps2, hsc2, hm2⟩)
      refine head_wp_zext rfl (by decide) <| ba_jnz_ult (fun hbv_lt => ?_) (fun _ => hskip)
      rw [ba_z64, hcv1] at hbv_lt
      have hbv_fl : bv.toNat < arrs1.flags.length :=
        hl1.flags_len.symm ▸ Nat.lt_of_lt_of_le hbv_lt hl1.cur_vars_le
      rw [hfl2]
      refine head_wp_zext rfl (by decide) <| ba_ld_fl hm2 (ba_z64 bv) hbv_fl <|
        ba_jnz_and1_ne0 ?_ hskip
      refine head_wp_call rfl <| hBumpVar (hp, bv, ()) m2 _ X ⟨h2, hp2, ps2, sc2,
        BumpBvRem hp h2 ext1 arrs2 R1,
        { cur_vars_lt := hcv2.symm ▸ Nat.lt_of_le_of_lt hl1.cur_vars_le
            (Nat.lt_trans hl1.max_vars_lt (by decide))
          hp_len := hcv2.symm ▸ hhp2.symm ▸ hl1.heap_len_arr.symm ▸ hl1.cur_vars_le
          ps_len := hcv2.symm ▸ hps2.symm ▸ hl1.pos_len.symm ▸ hl1.cur_vars_le
          sc_len := hcv2.symm ▸ hsc2.symm ▸ hl1.score_len.symm ▸ hl1.cur_vars_le
          sc_lt := ba_lt61 (hsc2.trans hl1.score_len) hl1.max_vars_lt },
        hP_bv hp h2 ext1 arrs2 R1 hl2 hp1.m6 hP2_cur, bumpMem_bv_eq hp h2 ext1 arrs2 R1 ▸ hm2,
        fun scinc3 hp3 ps3 sc3 m3 hhp3 hps3 hsc3 hm3' => head_wp_jump rfl rfl (hJk1 () m3
          ⟨h2.set_scinc scinc3, hp3, ps3, sc3,
            BumpHdrFrame.trans hfr12 (bumpHdrFrame_set_scinc h2 scinc3), hmcl2,
            hhp3.trans hhp2, hps3.trans hps2, hsc3.trans hsc2,
            bumpMem_bv_close (arrs := arrs2) hm3'⟩)⟩
  · refine head_wp_jnz (vc := allow_reasons) rfl (fun har => ?_) fun _ =>
      head_wp_jump rfl rfl (hJs () m
        ⟨h, ext, arrs, R, bumpPhase1BridgeW_self hW2b_refl allow_reasons hpre, hpre, hP, hm⟩)
    have hcov0 : BumpMarksCov h arrs.mark arrs.work_stk1 := by
      have hm0 := hpre.mode; simp only [BumpAnalyzedModePre, har] at hm0; exact hm0
    refine head_wp_call rfl <| hDel (hp, 0#64, ()) m _ X ⟨h, ext, arrs, R, hpre.m6, hpre.lengths,
      hP, hm, fun _del h1 ext1 arrs1 R1 m1 hs1 hm1' => ?_⟩
    have hcov1 := bumpMarksCov_congr_hdr (congrArg BumpCoreHdrExceptMcl.cur_vars hs1.hdr.core)
      (congrArg FullHdrCfg.max_vars hs1.hdr.cfg) hs1.mcl
      (hs1.mark_eq.symm ▸ hs1.work_stk1_eq.symm ▸ hcov0)
    refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJs () m1 ⟨h1, ext1, arrs1, R1,
        { hdr := hs1.hdr, m6 := hs1.m6, ext_w2a := hs1.ext_w2a, values_eq := hs1.values_eq,
          flags_eq := hs1.flags_eq, level_eq := hs1.level_eq, reason_eq := hs1.reason_eq,
          tmp_lits_eq := hs1.tmp_lits_eq, arena_eq := hs1.arena_eq, cov_pres := fun _ => hcov1,
          no_reasons := fun hf => Bool.noConfusion (hf.symm.trans har) },
        ⟨hs1.m6, hs1.lengths, by simp only [BumpAnalyzedModePre, har]; exact hcov1⟩, hs1.ok, hm1'⟩))
      fun _ => ?_
    refine head_wp_call rfl <| hDr (hp, ()) m1 _ X ⟨h1, ext1, arrs1, R1, hs1.m6, hs1.lengths,
      hs1.ok, hm1', fun _dr h2 ext2 arrs2 R2 m2 hs2 hm2' => ?_⟩
    have h02 := BumpHdrFrame.trans hs1.hdr hs2.hdr
    have hw02 := @m6ExtW2aRelW_trans W2b (fun {_ _ _} => hW2b_trans) _ _ _ hs1.ext_w2a hs2.ext_w2a
    have hva02 := hs2.values_eq.trans hs1.values_eq
    have hfl02 := hs2.flags_eq.trans hs1.flags_eq
    have hlv02 := hs2.level_eq.trans hs1.level_eq
    have hrs02 := hs2.reason_eq.trans hs1.reason_eq
    have htp02 := hs2.tmp_lits_eq.trans hs1.tmp_lits_eq
    have har02 := hs2.arena_eq.trans hs1.arena_eq
    have hcov2 := bumpMarksCov_congr_hdr (congrArg BumpCoreHdrExceptMcl.cur_vars hs2.hdr.core)
      (congrArg FullHdrCfg.max_vars hs2.hdr.cfg) hs2.mcl
      (hs2.mark_eq.symm ▸ hs2.work_stk1_eq.symm ▸ hcov1)
    refine head_wp_jnz rfl (fun _ => ?_) fun _ => head_wp_jump rfl rfl (hJs () m2
      ⟨h2, ext2, arrs2, R2,
        { hdr := h02, m6 := hs2.m6, ext_w2a := hw02, values_eq := hva02, flags_eq := hfl02,
          level_eq := hlv02, reason_eq := hrs02, tmp_lits_eq := htp02, arena_eq := har02,
          cov_pres := fun _ => hcov2,
          no_reasons := fun hf => Bool.noConfusion (hf.symm.trans har) },
        ⟨hs2.m6, hs2.lengths, by simp only [BumpAnalyzedModePre, har]; exact hcov2⟩, hs2.ok, hm2'⟩)
    refine head_wp_mul rfl rfl <| ba_ld_hdr (by decide) h2.slice_tmp_len hm2' ?_
    have hmcl02 : h.min_clr_len = h2.min_clr_len := (hs2.mcl.trans hs1.mcl).symm
    have hcv02 : h.cur_vars = h2.cur_vars :=
      (congrArg BumpCoreHdrExceptMcl.cur_vars h02.core).symm
    have hws02 : h.work_stk1 = h2.work_stk1 := (congrArg FullHdrCfg.work_stk1 h02.cfg).symm
    have hmk02 : h.mark = h2.mark := (congrArg FullHdrCfg.mark h02.cfg).symm
    have hlv02' : h.level = h2.level := (congrArg FullHdrCfg.level h02.cfg).symm
    have hrs02' : h.reason = h2.reason := (congrArg FullHdrCfg.reason h02.cfg).symm
    have htlp02 : h.tmp_lits = h2.tmp_lits := (congrArg FullHdrCfg.tmp_lits h02.cfg).symm
    have har02' : h.arena = h2.arena := (congrArg FullHdrCfg.arena h02.cfg).symm
    rw [hmcl02, hcv02, hws02, hmk02, hlv02', hrs02', htlp02, har02']
    exact bump_analyzed_reason_loop_wp hBumpD hRedD hs2.lengths hs2.m6 hcov2
      (fun hfr_k hmcl_k hmrk_k hws_k => hP_upd hs2.lengths hs2.ok hfr_k hmcl_k hmrk_k hws_k) hm2'
      fun h3 ext3 arrs3 R3 m3 hfr3 hm63 hext3 hl3 hva3 hfl3 hlv3 hrs3 htp3 har3 hcov3 hP3 hm3 =>
        hJs () m3 ⟨h3, ext3, arrs3, R3,
          { hdr := BumpHdrFrame.trans h02 hfr3, m6 := hm63,
            ext_w2a := @m6ExtW2aRelW_trans W2b (fun {_ _ _} => hW2b_trans) _ _ _ hw02 hext3,
            values_eq := hva3.trans hva02, flags_eq := hfl3.trans hfl02,
            level_eq := hlv3.trans hlv02, reason_eq := hrs3.trans hrs02,
            tmp_lits_eq := htp3.trans htp02, arena_eq := har3.trans har02,
            cov_pres := fun _ => hcov3,
            no_reasons := fun hf => Bool.noConfusion (hf.symm.trans har) },
          ⟨hm63, hl3, by simp only [BumpAnalyzedModePre, har]; exact hcov3⟩, hP3, hm3⟩

/-- WP soundness proof for `kissat_bump_analyzed` against `bumpAnalyzedSpec`. -/
public theorem kissat_bump_analyzed_wp (Γ : Env)
    (hDel : Γ.Has "kissat_delaying" delayingSpec)
    (hDr : Γ.Has "kissat_decision_rate_allow" decisionRateAllowSpec)
    (hBumpD : Γ.Has "kissat_bump_delay" bumpDelaySpec)
    (hRedD : Γ.Has "kissat_reduce_delay" reduceDelaySpec)
    (hSort : Γ.Has "kissat_sort_bump_queue" sortBumpQueueSpec)
    (hMtf : Γ.Has "kissat_move_to_front" moveToFrontSpec)
    (hBumpVar : Γ.Has "kissat_bump_variable" bumpVariableSpec)
    (hDecay : Γ.Has "kissat_bump_score_increment" bumpScoreIncrementSpec) :
    ∀ a m Q X, bumpAnalyzedSpec a m Q X →
      Func.wp Γ kissat_bump_analyzed_body a m Q X := by
  rintro ⟨hp, allow_reasons, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R, hpre, hm, hQ⟩
  exact kissat_bump_analyzed_wp_framed Γ M6ExtW2bPres (fun _ _ _ _ => rfl)
    (fun h12 h23 k h1 h8 => (h23 k h1 h8).trans (h12 k h1 h8))
    (fun _ _ _ R1 => R1 = R) (fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ hP _ _ _ _ => hP) (fun _ _ => trivial) (fun _ _ h => h)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (tiersCall_of_delaying hDel) (tiersCall_of_drAllow hDr)
    (tiersCall_of_bumpDelay hBumpD) (tiersCall_of_reduceDelay hRedD)
    (by
      rintro ⟨hp', n', ⟨⟩⟩ m0 Q0 X0 ⟨h0, qs0, ana0, rp0, ws0, sb0, R0, hpre0, _, hm0, hQ0⟩
      exact hSort (hp', n', ()) m0 Q0 X0 ⟨h0, qs0, ana0, rp0, ws0, sb0, R0, hpre0, hm0, hQ0⟩)
    (by
      rintro ⟨hp', v', ⟨⟩⟩ m0 Q0 X0 ⟨h0, qp0, qn0, qs0, vals0, R0, hok0, _, hm0, hQ0⟩
      exact hMtf (hp', v', ()) m0 Q0 X0 ⟨h0, qp0, qn0, qs0, vals0, R0, hok0, hm0, hQ0⟩)
    (by
      rintro ⟨hp', v', ⟨⟩⟩ m0 Q0 X0 ⟨h0, hp0, ps0, sc0, R0, hok0, _, hm0, hQ0⟩
      exact hBumpVar (hp', v', ()) m0 Q0 X0 ⟨h0, hp0, ps0, sc0, R0, hok0, hm0, hQ0⟩)
    (by
      rintro ⟨hp', ⟨⟩⟩ m0 Q0 X0 ⟨h0, sc0, R0, hok0, _, hm0, hQ0⟩
      exact hDecay (hp', ()) m0 Q0 X0 ⟨h0, sc0, R0, hok0, hm0, hQ0⟩)
    hpre rfl hm
    (fun _ _ _ _ h' ext' arrs' m' hR1 _ hpost hm' => hQ h' ext' arrs' m' hpost (hR1 ▸ hm'))

end LeanQbe.T.Examples.Kissat.Proofs.Bump
