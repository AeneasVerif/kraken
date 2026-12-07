/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_update_target_and_best_phases
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_without_updating_phases
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_after_conflict
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions for `Kissat.Spec.Backtrack` (`Proofs.Backtrack.Contracts`)

Provides `ArrContract` representations, canonical `toSpec.Le` bridges, and widened
`onFootprint` theorems for all `7` `Spec.Backtrack` operations (including both `7`-array
nonzero-level and `13`-array general variants for `kissat_assign_at_level` and
`kissat_assign`) (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Backtrack

/-! ## 1. Canonical Array Footprint Lists & `ArrSet` Bridges -/

/-- Exact `8`-array footprint of `kissat_deactivate_variable`. -/
@[expose] public def deactivateArrs : List ArrayFieldTag :=
  [.values, .flags, .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

/-- Exact `7`-array footprint of `kissat_assign*` when `alvl ≠ 0` (or no-op). -/
@[expose] public def assignArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos]

/-- Exact `13`-array footprint of general `kissat_assign*` (including `alvl = 0` deactivation). -/
@[expose] public def assignDeactArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos,
    .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

/-- Exact `3`-array footprint of `kissat_update_target_and_best_phases`. -/
@[expose] public def savePhasesArrs : List ArrayFieldTag :=
  [.values, .phases_target, .phases_best]

/-- Exact `11`-array footprint of `kissat_backtrack_without_updating_phases`. -/
@[expose] public def backtrackRawArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos,
    .q_stamp, .frame_trail, .heap, .pos, .score]

/-- Exact `13`-array footprint of `kissat_backtrack` & `kissat_backtrack_after_conflict`. -/
@[expose] public def backtrackArrs : List ArrayFieldTag :=
  [.values, .phases_target, .phases_best, .flags, .level, .reason, .trail, .trail_pos,
    .q_stamp, .frame_trail, .heap, .pos, .score]

public theorem deactivateArrs_nodup : deactivateArrs.Nodup := by decide
public theorem assignArrs_nodup : assignArrs.Nodup := by decide
public theorem assignDeactArrs_nodup : assignDeactArrs.Nodup := by decide
public theorem savePhasesArrs_nodup : savePhasesArrs.Nodup := by decide
public theorem backtrackRawArrs_nodup : backtrackRawArrs.Nodup := by decide
public theorem backtrackArrs_nodup : backtrackArrs.Nodup := by decide

private theorem deactivateArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h deactivateArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.q_prev vs.q_prev ⋆ array (t := i32) h.q_next vs.q_next ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.heap vs.heap ⋆
        array (t := i32) h.pos vs.pos ⋆ array64 h.score vs.score) := by
  simp only [deactivateArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem assignArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h assignArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases vs.phases ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.trail_pos vs.trail_pos) := by
  simp only [assignArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem assignDeactArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h assignDeactArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases vs.phases ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.trail_pos vs.trail_pos ⋆ array (t := i32) h.q_prev vs.q_prev ⋆
        array (t := i32) h.q_next vs.q_next ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
        array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
        array64 h.score vs.score) := by
  simp only [assignDeactArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem savePhasesArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h savePhasesArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases_target vs.phases_target ⋆
        array (t := i8) h.phases_best vs.phases_best) := by
  simp only [savePhasesArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem backtrackRawArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h backtrackRawArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
        array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
        array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
        array64 h.score vs.score) := by
  simp only [backtrackRawArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem backtrackArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h backtrackArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases_target vs.phases_target ⋆
        array (t := i8) h.phases_best vs.phases_best ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
        array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
        array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
        array64 h.score vs.score) := by
  simp only [backtrackArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

/-! ## 2. Shared Assignment Predicates (`assign*` / `assignAtLevel*`) -/

@[expose] public def assignNoopCond (lit : BitVec 32) (h : FullHdr) (vals : List (BitVec 8)) :
    Prop :=
  h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
    vals[lit.toNat]?.getD 0#8 ≠ 0#8

@[expose] public def assignHdrLvl0Match (h h' : FullHdr) : Prop :=
  ∃ unass' qsi' qss' qf' ql' hl', h' = assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl'

@[expose] public def assignActivePost (lit rsn alvl : BitVec 32) (h : FullHdr) (vs : ArrVals)
    (h' : FullHdr) (vs' : ArrVals) : Prop :=
  let v := lit.toNat / 2
  h.CfgEq h' ∧
  ¬ assignNoopCond lit h vs.values ∧
  h' = assignHdrSet h lit vs.flags alvl ∧
  vs'.values = (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8 ∧
  vs'.phases = (if h.probing = 0#64 then
    vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else vs.phases) ∧
  vs'.flags = (if alvl = 0#32 then
    vs.flags.set v (vs.flags[v]?.getD 0#32 &&& ~~~1#32) else vs.flags) ∧
  vs'.level = vs.level.set v alvl ∧
  vs'.reason = vs.reason.set v (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn) ∧
  vs'.trail = vs.trail.set h.trail_end.toNat lit ∧
  vs'.trail_pos = vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)

@[expose] public def assignDeactPre (lit alvl : BitVec 32) (h : FullHdr) (vs : ArrVals) : Prop :=
  AssignOk h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ∧
  ((assignNoopCond lit h vs.values ∨ alvl ≠ 0#32) ∨
    AssignDeactOk h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score)

@[expose] public def assignDeactPost (lit rsn alvl : BitVec 32) (h : FullHdr) (vs : ArrVals)
    (h' : FullHdr) (vs' : ArrVals) : Prop :=
  let v := lit.toNat / 2
  h.CfgEq h' ∧
  ¬ assignNoopCond lit h vs.values ∧
  if alvl ≠ 0#32 then
    h' = assignHdrSet h lit vs.flags alvl ∧
    vs'.values = (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8 ∧
    vs'.phases = (if h.probing = 0#64 then
      vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else vs.phases) ∧
    vs'.flags = vs.flags ∧ vs'.level = vs.level.set v alvl ∧
    vs'.reason = vs.reason.set v rsn ∧
    vs'.trail = vs.trail.set h.trail_end.toNat lit ∧
    vs'.trail_pos = vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat) ∧
    vs'.q_prev = vs.q_prev ∧ vs'.q_next = vs.q_next ∧ vs'.q_stamp = vs.q_stamp ∧
    vs'.heap = vs.heap ∧ vs'.pos = vs.pos ∧ vs'.score = vs.score
  else
    assignHdrLvl0Match h h' ∧
    vs'.values = (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8 ∧
    vs'.phases = (if h.probing = 0#64 then
      vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else vs.phases) ∧
    vs'.level = vs.level.set v 0#32 ∧ vs'.reason = vs.reason.set v 0xFFFFFFFF#32 ∧
    vs'.trail = vs.trail.set h.trail_end.toNat lit ∧
    vs'.trail_pos = vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat) ∧
    vs'.flags.length = vs.flags.length ∧ vs'.q_prev.length = vs.q_prev.length ∧
    vs'.q_next.length = vs.q_next.length ∧ vs'.q_stamp = vs.q_stamp ∧
    vs'.heap.length = vs.heap.length ∧ vs'.pos.length = vs.pos.length ∧
    vs'.score = vs.score

/-! ## 3. Variable Deactivation & Assignment Contracts -/

/-- Canonical `ArrContract` for `kissat_deactivate_variable(h, v, flag)` (`8` arrays). -/
@[expose] public def deactivateC : ArrContract [i64, i32, i32] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := deactivateArrs
  pre  := fun _ _ h vs =>
    h.cur_vars.toNat < 2 ^ 32 ∧
    2 * h.cur_vars.toNat ≤ vs.values.length ∧
    h.cur_vars.toNat ≤ vs.flags.length ∧ h.cur_vars.toNat ≤ vs.q_prev.length ∧
    h.cur_vars.toNat ≤ vs.q_next.length ∧ h.cur_vars.toNat ≤ vs.q_stamp.length ∧
    h.cur_vars.toNat ≤ vs.heap.length ∧ h.cur_vars.toNat ≤ vs.pos.length ∧
    h.cur_vars.toNat ≤ vs.score.length
  noop := fun (_, v, _, ()) _ h _ _ => h.cur_vars.toNat ≤ v.toNat
  post := fun (_, v, _, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    ¬ (h.cur_vars.toNat ≤ v.toNat) ∧
    (∃ unass' qsi' qss' qf' ql' hl', h' =
      (((((h.set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
        qss').set_q_first qf').set_q_last ql').set_heap_len hl') ∧
    vs'.values = vs.values ∧
    vs'.flags.length = vs.flags.length ∧ vs'.q_prev.length = vs.q_prev.length ∧
    vs'.q_next.length = vs.q_next.length ∧ vs'.q_stamp = vs.q_stamp ∧
    vs'.heap.length = vs.heap.length ∧ vs'.pos.length = vs.pos.length ∧
    vs'.score = vs.score

public theorem deactivateC_le : deactivateC.toSpec.Le kissatDeactivateVariableSpec := by
  rintro ⟨hp, v, flag, ⟨⟩⟩ m Q X
    ⟨⟨⟩, h, vs, R, ⟨hcv, hvals, hfl, hqp, hqn, hqs, hhp, hps, hsc⟩, hm, hNoop, hPost⟩
  dsimp [deactivateC] at hm hNoop hPost
  rw [deactivateArrSet_eq] at hm
  refine ⟨h, vs.values, vs.flags, vs.q_prev, vs.q_next, vs.q_stamp, vs.heap, vs.pos, vs.score,
    R, hcv, hvals, hfl, hqp, hqn, hqs, hhp, hps, hsc,
    sep_cast hm (by simp only [deactivateMem]; ac_rfl), ?_⟩
  by_cases hle : h.cur_vars.toNat ≤ v.toNat
  · simp only [hle, ↓reduceIte]
    exact hNoop () hle
  · simp only [hle, ↓reduceIte]
    intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m'
      hfl' hqp' hqn' hhp' hps' hm'
    let h' :=
      (((((h.set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
        qss').set_q_first qf').set_q_last ql').set_heap_len hl'
    let vs' := ((((vs.set .flags fl').set .q_prev qp').set .q_next qn').set .heap hp').set
      .pos ps'
    refine hPost () h' vs' m'
      ⟨rfl, hle, ⟨unass', qsi', qss', qf', ql', hl', rfl⟩, rfl, hfl', hqp', hqn', rfl,
        hhp', hps', rfl⟩ ?_
    rw [deactivateArrSet_eq]
    exact sep_cast hm' (by simp only [deactivateMem]; ac_rfl)

public theorem deactivateC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : deactivateArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (deactivateC.onFootprint big F W).Le kissatDeactivateVariableSpec := by
  arr_widen deactivateC using deactivateC_le

/-- `7`-array `ArrContract` for `kissat_assign_at_level(h, lit, rsn, alvl)` when `alvl ≠ 0`
or the no-op guard holds. -/
@[expose] public def assignAtLevelC : ArrContract [i64, i32, i32, i32] [] Unit where
  hp   := fun (hp, _, _, _, ()) => hp
  arrs := assignArrs
  pre  := fun (_, lit, _, alvl, ()) _ h vs =>
    AssignOk h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ∧
    (assignNoopCond lit h vs.values ∨ alvl ≠ 0#32)
  noop := fun (_, lit, _, _, ()) _ h vs _ => assignNoopCond lit h vs.values
  post := fun (_, lit, rsn, alvl, ()) _ h vs _ h' vs' => assignActivePost lit rsn alvl h vs h' vs'

private theorem assignAtLevelCore_le {hp : BitVec 64} {lit rsn alvl : BitVec 32}
    {m : Mem 64} {Q : Post []} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hm : (Eq (h.At hp) ⋆ ArrSet h assignArrs vs ⋆ R) m)
    (hNoop : ∀ res, assignNoopCond lit h vs.values → Q res m)
    (hPost : ∀ res h' vs' m', assignActivePost lit rsn alvl h vs h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' assignArrs vs' ⋆ R) m' → Q res m') :
    (AssignMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ⋆ R) m ∧
    if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
      Q () m
    else
      ∀ m', assignPostMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail
        vs.trail_pos lit rsn alvl R m' → Q () m' := by
  rw [assignArrSet_eq] at hm
  refine ⟨sep_cast hm (by simp only [AssignMem]; ac_rfl), ?_⟩
  by_cases hnc : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8
  · simp only [hnc, ↓reduceIte]
    exact hNoop () hnc
  · simp only [hnc, ↓reduceIte]
    intro m' hm'
    let v := lit.toNat / 2
    let h' := assignHdrSet h lit vs.flags alvl
    let vs' :=
      ((((((vs.set .values ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)).set
        .phases (if h.probing = 0#64 then
          vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else vs.phases)).set
        .flags (if alvl = 0#32 then
          vs.flags.set v (vs.flags[v]?.getD 0#32 &&& ~~~1#32) else vs.flags)).set
        .level (vs.level.set v alvl)).set
        .reason (vs.reason.set v (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn))).set
        .trail (vs.trail.set h.trail_end.toNat lit)).set
        .trail_pos (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat))
    refine hPost () h' vs' m' ⟨rfl, hnc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    rw [assignArrSet_eq]
    exact sep_cast hm' (by simp only [assignPostMem, AssignMem, v, h', vs']; ac_rfl)

public theorem assignAtLevelC_le : assignAtLevelC.toSpec.Le assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hok, hcnd⟩, hm, hNoop, hPost⟩
  dsimp [assignAtLevelC] at hm hNoop hPost
  dsimp only [assignNoopCond] at hcnd
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos, R,
    hok, ?_⟩
  have hcnd' : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32 := by
    rcases hcnd with (h0 | h0 | h0) | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr h0))
  simp only [hcnd', ↓reduceIte]
  exact assignAtLevelCore_le hm hNoop hPost

public theorem assignAtLevelC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : assignArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (assignAtLevelC.onFootprint big F W).Le assignAtLevelSpec := by
  arr_widen assignAtLevelC using assignAtLevelC_le

/-- General `13`-array `ArrContract` for `kissat_assign_at_level(h, lit, rsn, alvl)`. -/
@[expose] public def assignAtLevelDeactC : ArrContract [i64, i32, i32, i32] [] Unit where
  hp   := fun (hp, _, _, _, ()) => hp
  arrs := assignDeactArrs
  pre  := fun (_, lit, _, alvl, ()) _ h vs => assignDeactPre lit alvl h vs
  noop := fun (_, lit, _, _, ()) _ h vs _ => assignNoopCond lit h vs.values
  post := fun (_, lit, rsn, alvl, ()) _ h vs _ h' vs' => assignDeactPost lit rsn alvl h vs h' vs'

private theorem assignDeactCore_le {hp : BitVec 64} {lit rsn alvl : BitVec 32}
    {m : Mem 64} {Q : Post []} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    (hcnd : (assignNoopCond lit h vs.values ∨ alvl ≠ 0#32) ∨
      AssignDeactOk h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score)
    (hm : (Eq (h.At hp) ⋆ ArrSet h assignDeactArrs vs ⋆ R) m)
    (hNoop : ∀ res, assignNoopCond lit h vs.values → Q res m)
    (hPost : ∀ res h' vs' m', assignDeactPost lit rsn alvl h vs h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' assignDeactArrs vs' ⋆ R) m' → Q res m') :
    if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32 then
      (AssignMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ⋆
        (AssignDeactExtraMem h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score ⋆ R)) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        ∀ m', assignPostMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail
          vs.trail_pos lit rsn alvl
          (AssignDeactExtraMem h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score ⋆ R)
          m' → Q () m'
    else
      ∃ (qp qn qs hpA ps : List (BitVec 32)) (sc : List (BitVec 64)),
        AssignDeactOk h qp qn qs hpA ps sc ∧
        (AssignMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ⋆
          AssignDeactExtraMem h qp qn qs hpA ps sc ⋆ R) m ∧
        ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
          fl'.length = vs.flags.length → qp'.length = qp.length → qn'.length = qn.length →
          hp'.length = hpA.length → ps'.length = ps.length →
          assignPostLvl0Mem hp h vs.values vs.phases vs.level vs.reason vs.trail vs.trail_pos lit
            unass' qsi' qss' qf' ql' hl' fl' qp' qn' qs hp' ps' sc R m' →
          Q () m' := by
  rw [assignDeactArrSet_eq] at hm
  by_cases hbr : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32
  · simp only [hbr, ↓reduceIte]
    refine ⟨sep_cast hm (by simp only [AssignMem, AssignDeactExtraMem]; ac_rfl), ?_⟩
    by_cases hnc : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8
    · simp only [hnc, ↓reduceIte]
      exact hNoop () hnc
    · simp only [hnc, ↓reduceIte]
      have halvl : alvl ≠ 0#32 := by
        rcases hbr with h0 | h0 | h0 | hnz
        · exact False.elim (hnc (Or.inl h0))
        · exact False.elim (hnc (Or.inr (Or.inl h0)))
        · exact False.elim (hnc (Or.inr (Or.inr h0)))
        · exact hnz
      intro m' hm'
      let v := lit.toNat / 2
      let h' := assignHdrSet h lit vs.flags alvl
      let vs' :=
        ((((((vs.set .values ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)).set
          .phases (if h.probing = 0#64 then
            vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else vs.phases)).set
          .level (vs.level.set v alvl)).set
          .reason (vs.reason.set v rsn)).set
          .trail (vs.trail.set h.trail_end.toNat lit)).set
          .trail_pos (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)))
      have hne0 : ¬ (alvl = 0#32) := halvl
      have hdp : assignDeactPost lit rsn alvl h vs h' vs' := by
        dsimp [assignDeactPost]
        refine ⟨rfl, hnc, ?_⟩
        split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · contradiction
      refine hPost () h' vs' m' hdp ?_
      rw [assignDeactArrSet_eq]
      dsimp only [assignPostMem, AssignMem, AssignDeactExtraMem] at hm'
      simp only [hne0, ↓reduceIte] at hm'
      exact sep_cast hm' (by dsimp only [v, h', vs']; ac_rfl)
  · simp only [hbr, ↓reduceIte]
    have hbr' : ¬ (assignNoopCond lit h vs.values ∨ alvl ≠ 0#32) := by
      intro h0
      rcases h0 with (h1 | h1 | h1) | h1
      · exact hbr (Or.inl h1)
      · exact hbr (Or.inr (Or.inl h1))
      · exact hbr (Or.inr (Or.inr (Or.inl h1)))
      · exact hbr (Or.inr (Or.inr (Or.inr h1)))
    have hdeact : AssignDeactOk h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score :=
      hcnd.resolve_left hbr'
    have hnc : ¬ (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8) := fun h0 => by
      rcases h0 with h0 | h0 | h0 <;> exact hbr (by simp [h0])
    have halvl : ¬ (alvl ≠ 0#32) := fun h0 => hbr (Or.inr (Or.inr (Or.inr h0)))
    refine ⟨vs.q_prev, vs.q_next, vs.q_stamp, vs.heap, vs.pos, vs.score, hdeact,
      sep_cast hm (by simp only [AssignMem, AssignDeactExtraMem]; ac_rfl), ?_⟩
    intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m'
      hfl' hqp' hqn' hhp' hps' hm'
    let v := lit.toNat / 2
    let h' := assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl'
    let vs' :=
      ((((((((((vs.set .values ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)).set
        .phases (if h.probing = 0#64 then
          vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else vs.phases)).set
        .flags fl').set
        .level (vs.level.set v 0#32)).set
        .reason (vs.reason.set v 0xFFFFFFFF#32)).set
        .trail (vs.trail.set h.trail_end.toNat lit)).set
        .trail_pos (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat))).set
        .q_prev qp').set
        .q_next qn').set
        .heap hp').set
        .pos ps'
    have hdp : assignDeactPost lit rsn alvl h vs h' vs' := by
      dsimp [assignDeactPost]
      refine ⟨rfl, hnc, ?_⟩
      split
      · contradiction
      · exact ⟨⟨unass', qsi', qss', qf', ql', hl', rfl⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, hfl', hqp', hqn', rfl, hhp', hps', rfl⟩
    refine hPost () h' vs' m' hdp ?_
    rw [assignDeactArrSet_eq]
    exact sep_cast hm' (by
      simp only [assignPostLvl0Mem, AssignMem, AssignDeactExtraMem, v, h', vs']
      ac_rfl)

public theorem assignAtLevelDeactC_le : assignAtLevelDeactC.toSpec.Le assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hok, hcnd⟩, hm, hNoop, hPost⟩
  dsimp [assignAtLevelDeactC] at hm hNoop hPost
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos, ?_⟩
  by_cases hbr :
      (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32)
  · refine ⟨AssignDeactExtraMem h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score ⋆ R,
      hok, ?_⟩
    have hcore := assignDeactCore_le hcnd hm hNoop hPost
    simp only [hbr, ↓reduceIte] at hcore ⊢
    exact hcore
  · refine ⟨R, hok, ?_⟩
    have hcore := assignDeactCore_le hcnd hm hNoop hPost
    simp only [hbr, ↓reduceIte] at hcore ⊢
    exact hcore

public theorem assignAtLevelDeactC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : assignDeactArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (assignAtLevelDeactC.onFootprint big F W).Le assignAtLevelSpec := by
  arr_widen assignAtLevelDeactC using assignAtLevelDeactC_le

/-- `7`-array `ArrContract` for `kissat_assign(h, lit, rsn)` when `cur_level ≠ 0` (or no-op). -/
@[expose] public def assignC : ArrContract [i64, i32, i32] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := assignArrs
  pre  := fun (_, lit, _, ()) _ h vs =>
    AssignOk h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ∧
    (assignNoopCond lit h vs.values ∨ BitVec.ofNat 32 h.cur_level.toNat ≠ 0#32)
  noop := fun (_, lit, _, ()) _ h vs _ => assignNoopCond lit h vs.values
  post := fun (_, lit, rsn, ()) _ h vs _ h' vs' =>
    assignActivePost lit rsn (BitVec.ofNat 32 h.cur_level.toNat) h vs h' vs'

public theorem assignC_le : assignC.toSpec.Le assignSpec := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hok, hcnd⟩, hm, hNoop, hPost⟩
  dsimp [assignC] at hm hNoop hPost
  dsimp only [assignNoopCond] at hcnd
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos, R,
    hok, ?_⟩
  dsimp only
  have hcnd' : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ BitVec.ofNat 32 h.cur_level.toNat ≠ 0#32 := by
    rcases hcnd with (h0 | h0 | h0) | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr h0))
  simp only [hcnd', ↓reduceIte]
  exact assignAtLevelCore_le hm hNoop hPost

public theorem assignC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : assignArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (assignC.onFootprint big F W).Le assignSpec := by
  arr_widen assignC using assignC_le

/-- General `13`-array `ArrContract` for `kissat_assign(h, lit, rsn)`. -/
@[expose] public def assignDeactC : ArrContract [i64, i32, i32] [] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := assignDeactArrs
  pre  := fun (_, lit, _, ()) _ h vs =>
    assignDeactPre lit (BitVec.ofNat 32 h.cur_level.toNat) h vs
  noop := fun (_, lit, _, ()) _ h vs _ => assignNoopCond lit h vs.values
  post := fun (_, lit, rsn, ()) _ h vs _ h' vs' =>
    assignDeactPost lit rsn (BitVec.ofNat 32 h.cur_level.toNat) h vs h' vs'

public theorem assignDeactC_le : assignDeactC.toSpec.Le assignSpec := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hok, hcnd⟩, hm, hNoop, hPost⟩
  dsimp [assignDeactC] at hm hNoop hPost
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos, ?_⟩
  by_cases hbr :
      (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ BitVec.ofNat 32 h.cur_level.toNat ≠ 0#32)
  · refine ⟨AssignDeactExtraMem h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score ⋆ R,
      hok, ?_⟩
    have hcore := assignDeactCore_le hcnd hm hNoop hPost
    dsimp only
    simp only [hbr, ↓reduceIte] at hcore ⊢
    exact hcore
  · refine ⟨R, hok, ?_⟩
    have hcore := assignDeactCore_le hcnd hm hNoop hPost
    dsimp only
    simp only [hbr, ↓reduceIte] at hcore ⊢
    exact hcore

public theorem assignDeactC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : assignDeactArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (assignDeactC.onFootprint big F W).Le assignSpec := by
  arr_widen assignDeactC using assignDeactC_le

/-! ## 4. Phase Saving & Backtrack Contracts -/

private theorem savePhasesHdrSet_cfg (h : FullHdr) : h.CfgEq (savePhasesHdrSet h) := by
  unfold savePhasesHdrSet
  by_cases h0 : h.probing ≠ 0#64 ∨ h.stable = 0#64
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    split <;> split <;> rfl

/-- Canonical `ArrContract` for `kissat_update_target_and_best_phases(h)` (`3` arrays). -/
@[expose] public def updateTargetAndBestPhasesC : ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := savePhasesArrs
  pre  := fun _ _ h vs => SavePhasesOk h vs.values vs.phases_target vs.phases_best
  post := fun _ _ h vs _ h' vs' =>
    let doSave := h.probing = 0#64 ∧ h.stable ≠ 0#64
    let ass := savePhasesAssigned h
    let doTgt := decide (doSave ∧ h.target_assigned.toNat < ass.toNat)
    let doBst := decide (doSave ∧ h.best_assigned.toNat < ass.toNat)
    h.CfgEq h' ∧
    h' = savePhasesHdrSet h ∧
    vs'.values = vs.values ∧
    SavePhasesArrPost h.cur_vars.toNat doTgt vs.values vs.phases_target vs'.phases_target ∧
    SavePhasesArrPost h.cur_vars.toNat doBst vs.values vs.phases_best vs'.phases_best

public theorem updateTargetAndBestPhasesC_le :
    updateTargetAndBestPhasesC.toSpec.Le updateTargetAndBestPhasesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [updateTargetAndBestPhasesC] at hok hm hPost
  rw [savePhasesArrSet_eq] at hm
  refine ⟨h, vs.values, vs.phases_target, vs.phases_best, R, hok,
    sep_cast hm (by simp only [SavePhasesMem]; ac_rfl), ?_⟩
  dsimp only
  intro ptgt' pbst' m' htgt hbst hm'
  let vs' := (vs.set .phases_target ptgt').set .phases_best pbst'
  refine hPost () (savePhasesHdrSet h) vs' m'
    ⟨savePhasesHdrSet_cfg h, rfl, rfl, htgt, hbst⟩ ?_
  rw [savePhasesArrSet_eq]
  exact sep_cast hm' (by simp only [SavePhasesMem]; ac_rfl)

public theorem updateTargetAndBestPhasesC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : savePhasesArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (updateTargetAndBestPhasesC.onFootprint big F W).Le updateTargetAndBestPhasesSpec := by
  arr_widen updateTargetAndBestPhasesC using updateTargetAndBestPhasesC_le

/-- Canonical `ArrContract` for `kissat_backtrack_without_updating_phases` (`11` arrays). -/
@[expose] public def backtrackWithoutUpdatingPhasesC : ArrContract [i64, i64] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := backtrackRawArrs
  pre  := fun (_, target_lvl, ()) _ h vs =>
    BacktrackRawOk h vs.values vs.flags vs.level vs.reason vs.trail vs.trail_pos
      vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score target_lvl
  noop := fun (_, target_lvl, ()) _ h _ _ => h.cur_level.toNat ≤ target_lvl.toNat
  post := fun (_, target_lvl, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    ¬ (h.cur_level.toNat ≤ target_lvl.toNat) ∧
    (∃ hl' unass' qsi' qss' te' prop',
      h' = backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' target_lvl ∧
      BacktrackRawPost h vs.values vs.level vs.reason vs.trail vs.trail_pos
        vs.frame_trail vs.heap vs.pos target_lvl hl' unass' qsi' qss' te' prop'
        vs'.values vs'.level vs'.reason vs'.trail vs'.trail_pos vs'.heap vs'.pos) ∧
    vs'.flags = vs.flags ∧ vs'.q_stamp = vs.q_stamp ∧
    vs'.frame_trail = vs.frame_trail ∧ vs'.score = vs.score

public theorem backtrackWithoutUpdatingPhasesC_le :
    backtrackWithoutUpdatingPhasesC.toSpec.Le backtrackWithoutUpdatingPhasesSpec := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, hNoop, hPost⟩
  dsimp [backtrackWithoutUpdatingPhasesC] at hok hm hNoop hPost
  rw [backtrackRawArrSet_eq] at hm
  refine ⟨h, vs.values, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
    vs.q_stamp, vs.frame_trail, vs.heap, vs.pos, vs.score, R, hok,
    sep_cast hm (by simp only [BacktrackRawMem]; ac_rfl), ?_⟩
  by_cases hle : h.cur_level.toNat ≤ target_lvl.toNat
  · simp only [hle, ↓reduceIte]
    exact hNoop () hle
  · simp only [hle, ↓reduceIte]
    intro hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' m' hpost hm'
    let h' := backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' target_lvl
    let vs' := ((((((vs.set .values vals').set .level lvl').set .reason rsns').set
      .trail trl').set .trail_pos tpos').set .heap hp').set .pos ps'
    refine hPost () h' vs' m'
      ⟨rfl, hle, ⟨hl', unass', qsi', qss', te', prop', rfl, hpost⟩, rfl, rfl, rfl, rfl⟩ ?_
    rw [backtrackRawArrSet_eq]
    exact sep_cast hm' (by simp only [BacktrackRawMem]; ac_rfl)

public theorem backtrackWithoutUpdatingPhasesC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : backtrackRawArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (backtrackWithoutUpdatingPhasesC.onFootprint big F W).Le
      backtrackWithoutUpdatingPhasesSpec := by
  arr_widen backtrackWithoutUpdatingPhasesC using backtrackWithoutUpdatingPhasesC_le

/-- Canonical `ArrContract` for `kissat_backtrack(h, target_lvl)` (`13` arrays). -/
@[expose] public def backtrackC : ArrContract [i64, i64] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := backtrackArrs
  pre  := fun (_, target_lvl, ()) _ h vs =>
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level
      vs.reason vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos
      vs.score target_lvl
  noop := fun (_, target_lvl, ()) _ h _ _ => h.cur_level.toNat ≤ target_lvl.toNat
  post := fun (_, target_lvl, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    ¬ (h.cur_level.toNat ≤ target_lvl.toNat) ∧
    (∃ ta' ba' hl' unass' qsi' qss' te' prop',
      h' = backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl ∧
      BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
        vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos target_lvl hl' unass'
        qsi' qss' te' prop' vs'.values vs'.phases_target vs'.phases_best vs'.level
        vs'.reason vs'.trail vs'.trail_pos vs'.heap vs'.pos) ∧
    vs'.flags = vs.flags ∧ vs'.q_stamp = vs.q_stamp ∧
    vs'.frame_trail = vs.frame_trail ∧ vs'.score = vs.score

public theorem backtrackC_le : backtrackC.toSpec.Le backtrackSpec := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, hNoop, hPost⟩
  dsimp [backtrackC] at hok hm hNoop hPost
  rw [backtrackArrSet_eq] at hm
  refine ⟨h, vs.values, vs.phases_target, vs.phases_best, vs.flags, vs.level, vs.reason,
    vs.trail, vs.trail_pos, vs.q_stamp, vs.frame_trail, vs.heap, vs.pos, vs.score, R,
    hok, sep_cast hm (by simp only [BacktrackMem]; ac_rfl), ?_⟩
  by_cases hle : h.cur_level.toNat ≤ target_lvl.toNat
  · simp only [hle, ↓reduceIte]
    exact hNoop () hle
  · simp only [hle, ↓reduceIte]
    intro ta' ba' hl' unass' qsi' qss' te' prop'
      vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps' m' hpost hm'
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
    let vs' := ((((((((vs.set .values vals').set .phases_target ptgt').set
      .phases_best pbst').set .level lvl').set .reason rsns').set .trail trl').set
      .trail_pos tpos').set .heap hp').set .pos ps'
    refine hPost () h' vs' m'
      ⟨rfl, hle, ⟨ta', ba', hl', unass', qsi', qss', te', prop', rfl, hpost⟩,
        rfl, rfl, rfl, rfl⟩ ?_
    rw [backtrackArrSet_eq]
    exact sep_cast hm' (by simp only [BacktrackMem]; ac_rfl)

public theorem backtrackC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : backtrackArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (backtrackC.onFootprint big F W).Le backtrackSpec := by
  arr_widen backtrackC using backtrackC_le

/-- Canonical `ArrContract` for `kissat_backtrack_after_conflict(h, target_lvl)`. -/
@[expose] public def backtrackAfterConflictC : ArrContract [i64, i64] [] Unit := backtrackC

public theorem backtrackAfterConflictC_le :
    backtrackAfterConflictC.toSpec.Le backtrackAfterConflictSpec :=
  backtrackC_le

public theorem backtrackAfterConflictC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : backtrackArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (backtrackAfterConflictC.onFootprint big F W).Le backtrackAfterConflictSpec :=
  backtrackC_widen hsub hnd hF

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
