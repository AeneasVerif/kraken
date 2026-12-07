/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores_impl
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_score_increment
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_variable
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_move_to_front
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_reassign_queue_stamps
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_sort_bump_queue
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_analyzed
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions for `Kissat.Spec.Bump` (`Proofs.Bump.Contracts`)

Provides `ArrContract` / `M6ArrContract` representations, canonical `toSpec.Le` bridges,
and widened `onFootprint` theorems for all `8` header-backed `Bump` specs (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-! ## 1. Footprint Tag Lists & Separation Equivalences -/

@[expose] public def scoreArrs : List ArrayFieldTag := [.score]
@[expose] public def bumpVarArrs : List ArrayFieldTag := [.heap, .pos, .score]
@[expose] public def moveToFrontArrs : List ArrayFieldTag := [.q_prev, .q_next, .q_stamp, .values]
@[expose] public def queueReassignArrs : List ArrayFieldTag := [.q_next, .q_stamp]
@[expose] public def sortBumpQueueArrs : List ArrayFieldTag :=
  [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf]
@[expose] public def bumpAnalyzedArrs : List ArrayFieldTag :=
  [.values, .mark, .flags, .level, .reason, .tmp_lits, .repr, .arena,
   .heap, .pos, .q_prev, .q_next, .q_stamp, .wsort, .work_stk1, .score, .scratch_buf]

public theorem scoreArrs_nodup : scoreArrs.Nodup := by decide
public theorem bumpVarArrs_nodup : bumpVarArrs.Nodup := by decide
public theorem moveToFrontArrs_nodup : moveToFrontArrs.Nodup := by decide
public theorem queueReassignArrs_nodup : queueReassignArrs.Nodup := by decide
public theorem sortBumpQueueArrs_nodup : sortBumpQueueArrs.Nodup := by decide
public theorem bumpAnalyzedArrs_nodup : bumpAnalyzedArrs.Nodup := by decide

/-- Project the `17` arrays of `kissat_bump_analyzed` from `ArrVals`. -/
@[expose] public def toBumpArrs (vs : ArrVals) : BumpArrs :=
  ⟨vs.values, vs.mark, vs.flags, vs.level, vs.reason, vs.tmp_lits, vs.repr, vs.arena,
   vs.heap, vs.pos, vs.q_prev, vs.q_next, vs.q_stamp, vs.wsort, vs.work_stk1,
   vs.score, vs.scratch_buf⟩

/-- Update `ArrVals` from an output `BumpArrs` bundle. -/
@[expose] public def ofBumpArrs (vs : ArrVals) (arrs : BumpArrs) : ArrVals :=
  { vs with
    values := arrs.values, mark := arrs.mark, flags := arrs.flags, level := arrs.level,
    reason := arrs.reason, tmp_lits := arrs.tmp_lits, repr := arrs.repr, arena := arrs.arena,
    heap := arrs.heap, pos := arrs.pos, q_prev := arrs.q_prev, q_next := arrs.q_next,
    q_stamp := arrs.q_stamp, wsort := arrs.wsort, work_stk1 := arrs.work_stk1,
    score := arrs.score, scratch_buf := arrs.scratch_buf }

private theorem toBumpArrs_ofBumpArrs (vs : ArrVals) (arrs : BumpArrs) :
    toBumpArrs (ofBumpArrs vs arrs) = arrs := by
  cases arrs; rfl

private theorem scoreArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h scoreArrs vs = array64 h.score vs.score := by
  simp only [scoreArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp]

private theorem bumpVarArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h bumpVarArrs vs =
      (array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
        array64 h.score vs.score) := by
  simp only [bumpVarArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem mtfArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h moveToFrontArrs vs =
      (array (t := i32) h.q_prev vs.q_prev ⋆ array (t := i32) h.q_next vs.q_next ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i8) h.values vs.values) := by
  simp only [moveToFrontArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem queueReassignArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h queueReassignArrs vs =
      (array (t := i32) h.q_next vs.q_next ⋆ array (t := i32) h.q_stamp vs.q_stamp) := by
  simp only [queueReassignArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp]

private theorem sortBumpArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h sortBumpQueueArrs vs =
      (array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [sortBumpQueueArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem bumpMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) :
    BumpMem hp h ext (toBumpArrs vs) =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bumpAnalyzedArrs vs) := by
  simp only [BumpMem, toBumpArrs, bumpAnalyzedArrs, ArrSet, ArrSet.sepL, List.map, arrAtom,
    sep_emp, sep_assoc]

/-! ## 2. Score & Variable Contracts -/

/-- Canonical `ArrContract` for `kissat_rescale_scores(h)` (`[score]`). -/
@[expose] public def rescaleScoresC : ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := scoreArrs
  pre  := fun _ _ h vs => ScoreOk h vs.score
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ scinc', h' = h.set_scinc scinc') ∧
    vs'.score.length = vs.score.length

public theorem rescaleScoresC_le : rescaleScoresC.toSpec.Le rescaleScoresSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [rescaleScoresC] at hok hm hPost
  rw [scoreArrSet_eq] at hm
  refine ⟨h, vs.score, R, hok, hm, ?_⟩
  intro scinc' sc' m' hlen hm'
  refine hPost () (h.set_scinc scinc') (vs.set .score sc') m' ⟨rfl, ⟨scinc', rfl⟩, hlen⟩ ?_
  rw [scoreArrSet_eq]; exact hm'

public theorem rescaleScoresC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : scoreArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (rescaleScoresC.onFootprint big F W).Le rescaleScoresSpec :=
  rescaleScoresC.widen_le rescaleScoresC_le hsub hnd scoreArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

/-- Canonical `ArrContract` for `kissat_rescale_scores_impl(h)`. -/
@[expose] public def rescaleScoresImplC : ArrContract [i64] [] Unit := rescaleScoresC

public theorem rescaleScoresImplC_le : rescaleScoresImplC.toSpec.Le rescaleScoresImplSpec :=
  rescaleScoresC_le

public theorem rescaleScoresImplC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : scoreArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (rescaleScoresImplC.onFootprint big F W).Le rescaleScoresImplSpec :=
  rescaleScoresC_widen hsub hnd hF

/-- Canonical `ArrContract` for `kissat_bump_score_increment(h)`. -/
@[expose] public def bumpScoreIncrementC : ArrContract [i64] [] Unit := rescaleScoresC

public theorem bumpScoreIncrementC_le :
    bumpScoreIncrementC.toSpec.Le bumpScoreIncrementSpec :=
  rescaleScoresC_le

public theorem bumpScoreIncrementC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : scoreArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (bumpScoreIncrementC.onFootprint big F W).Le bumpScoreIncrementSpec :=
  rescaleScoresC_widen hsub hnd hF

/-- Canonical `ArrContract` for `kissat_bump_variable(h, v)`. -/
@[expose] public def bumpVariableC : ArrContract [i64, i32] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := bumpVarArrs
  pre  := fun _ _ h vs => BumpVarOk h vs.heap vs.pos vs.score
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ scinc', h' = h.set_scinc scinc') ∧
    vs'.heap.length = vs.heap.length ∧
    vs'.pos.length = vs.pos.length ∧
    vs'.score.length = vs.score.length

public theorem bumpVariableC_le : bumpVariableC.toSpec.Le bumpVariableSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [bumpVariableC] at hok hm hPost
  rw [bumpVarArrSet_eq] at hm
  refine ⟨h, vs.heap, vs.pos, vs.score, R, hok, sep_cast hm (by ac_rfl), ?_⟩
  intro scinc' hp' ps' sc' m' hhp hps hsc hm'
  let h' := h.set_scinc scinc'
  let vs' := ((vs.set .heap hp').set .pos ps').set .score sc'
  refine hPost () h' vs' m' ⟨rfl, ⟨scinc', rfl⟩, hhp, hps, hsc⟩ ?_
  rw [bumpVarArrSet_eq]
  exact sep_cast hm' (by ac_rfl)

public theorem bumpVariableC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : bumpVarArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (bumpVariableC.onFootprint big F W).Le bumpVariableSpec :=
  bumpVariableC.widen_le bumpVariableC_le hsub hnd bumpVarArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

/-! ## 3. VMTF Queue & Analyzed Contracts -/

/-- Canonical `ArrContract` for `kissat_move_to_front(h, v)`. -/
@[expose] public def moveToFrontC : ArrContract [i64, i32] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := moveToFrontArrs
  pre  := fun _ _ h vs => MoveToFrontOk h vs.q_prev vs.q_next vs.q_stamp vs.values
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ qf' ql' qcs' qsi' qss', h' = queueHdrSet h qf' ql' qcs' qsi' qss') ∧
    vs'.q_prev.length = vs.q_prev.length ∧
    vs'.q_next.length = vs.q_next.length ∧
    vs'.q_stamp.length = vs.q_stamp.length ∧
    vs'.values = vs.values

public theorem moveToFrontC_le : moveToFrontC.toSpec.Le moveToFrontSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [moveToFrontC] at hok hm hPost
  rw [mtfArrSet_eq] at hm
  refine ⟨h, vs.q_prev, vs.q_next, vs.q_stamp, vs.values, R, hok, sep_cast hm (by ac_rfl), ?_⟩
  intro qp' qn' qs' qf' ql' qcs' qsi' qss' m' hqp hqn hqs hm'
  let h' := queueHdrSet h qf' ql' qcs' qsi' qss'
  let vs' := ((vs.set .q_prev qp').set .q_next qn').set .q_stamp qs'
  refine hPost () h' vs' m' ⟨rfl, ⟨qf', ql', qcs', qsi', qss', rfl⟩, hqp, hqn, hqs, rfl⟩ ?_
  rw [mtfArrSet_eq]
  exact sep_cast hm' (by ac_rfl)

public theorem moveToFrontC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : moveToFrontArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (moveToFrontC.onFootprint big F W).Le moveToFrontSpec :=
  moveToFrontC.widen_le moveToFrontC_le hsub hnd moveToFrontArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

/-- Canonical `ArrContract` for `kissat_reassign_queue_stamps(h)`. -/
@[expose] public def reassignQueueStampsC : ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := queueReassignArrs
  pre  := fun _ _ h vs => QueueReassignOk h vs.q_next vs.q_stamp
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ qcs' qss', h' = (h.set_q_cur_stamp qcs').set_q_search_stamp qss') ∧
    vs'.q_next = vs.q_next ∧
    vs'.q_stamp.length = vs.q_stamp.length

public theorem reassignQueueStampsC_le :
    reassignQueueStampsC.toSpec.Le reassignQueueStampsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [reassignQueueStampsC] at hok hm hPost
  rw [queueReassignArrSet_eq] at hm
  refine ⟨h, vs.q_next, vs.q_stamp, R, hok, sep_cast hm (by ac_rfl), ?_⟩
  intro qcs' qss' qs' m' hqs hm'
  let h' := (h.set_q_cur_stamp qcs').set_q_search_stamp qss'
  let vs' := vs.set .q_stamp qs'
  refine hPost () h' vs' m' ⟨rfl, ⟨qcs', qss', rfl⟩, rfl, hqs⟩ ?_
  rw [queueReassignArrSet_eq]
  exact sep_cast hm' (by ac_rfl)

public theorem reassignQueueStampsC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : queueReassignArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (reassignQueueStampsC.onFootprint big F W).Le reassignQueueStampsSpec :=
  reassignQueueStampsC.widen_le reassignQueueStampsC_le hsub hnd queueReassignArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

/-- Canonical `ArrContract` for `kissat_sort_bump_queue(h, n)`. -/
@[expose] public def sortBumpQueueC : ArrContract [i64, i64] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := sortBumpQueueArrs
  pre  := fun (_, n, ()) _ h vs =>
    SortBumpQueuePre h vs.q_stamp vs.work_stk1 vs.repr vs.wsort vs.scratch_buf n
  post := fun (_, n, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    h' = h ∧
    vs'.q_stamp = vs.q_stamp ∧
    SortBumpQueuePost h vs.work_stk1 vs.repr vs.wsort vs.scratch_buf
      vs'.work_stk1 vs'.repr vs'.wsort vs'.scratch_buf n

public theorem sortBumpQueueC_le : sortBumpQueueC.toSpec.Le sortBumpQueueSpec := by
  rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [sortBumpQueueC] at hok hm hPost
  rw [sortBumpArrSet_eq] at hm
  refine ⟨h, vs.q_stamp, vs.work_stk1, vs.repr, vs.wsort, vs.scratch_buf, R,
    hok, sep_cast hm (by ac_rfl), ?_⟩
  intro ana' rp' ws' sb' m' hpost hm'
  let vs' := (((vs.set .work_stk1 ana').set .repr rp').set .wsort ws').set .scratch_buf sb'
  refine hPost () h vs' m' ⟨rfl, rfl, rfl, hpost⟩ ?_
  rw [sortBumpArrSet_eq]
  exact sep_cast hm' (by ac_rfl)

public theorem sortBumpQueueC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : sortBumpQueueArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (sortBumpQueueC.onFootprint big F W).Le sortBumpQueueSpec :=
  sortBumpQueueC.widen_le sortBumpQueueC_le hsub hnd sortBumpQueueArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

/-- Canonical `M6ArrContract` for `kissat_bump_analyzed(h, allow_reasons)` (`17` arrays + `M6`). -/
@[expose] public def bumpAnalyzedC : M6ArrContract [i64, .bool] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := bumpAnalyzedArrs
  pre  := fun (hp, allow_reasons, ()) _ h ext vs =>
    BumpAnalyzedPre allow_reasons hp h ext (toBumpArrs vs)
  post := fun (hp, allow_reasons, ()) _ h ext vs _ h' ext' vs' =>
    h.CfgEq h' ∧
    BumpAnalyzedPost allow_reasons hp h h' ext ext' (toBumpArrs vs) (toBumpArrs vs')

public theorem bumpAnalyzedC_le : bumpAnalyzedC.toSpec.Le bumpAnalyzedSpec := by
  rintro ⟨hp, allow_reasons, ⟨⟩⟩ m Q X ⟨⟨⟩, h, ext, vs, R, hpre, hm, _, hPost⟩
  dsimp [bumpAnalyzedC] at hpre hm hPost
  rw [← bumpMem_eq_arrSet] at hm
  refine ⟨h, ext, toBumpArrs vs, R, hpre, hm, ?_⟩
  intro h' ext' arrs' m' hpost hm'
  let vs' := ofBumpArrs vs arrs'
  have hcfg : h.CfgEq h' := hpost.hdr.cfg
  have heq : toBumpArrs vs' = arrs' := toBumpArrs_ofBumpArrs vs arrs'
  refine hPost () h' ext' vs' m' ⟨hcfg, heq ▸ hpost⟩ ?_
  rw [← bumpMem_eq_arrSet, heq]
  exact hm'

public theorem bumpAnalyzedC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → List (BitVec 64) → ArrVals → Prop}
    (hsub : bumpAnalyzedArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (bumpAnalyzedC.onFootprint big F W).Le bumpAnalyzedSpec :=
  bumpAnalyzedC.widen_le bumpAnalyzedC_le hsub hnd bumpAnalyzedArrs_nodup
    (fun _ _ _ _ _ _ _ _ _ hp => hp.1) hF

end LeanQbe.T.Examples.Kissat.Proofs.Bump
