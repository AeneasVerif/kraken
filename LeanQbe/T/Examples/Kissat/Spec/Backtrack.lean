/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Backtrack` (`Spec.Backtrack`)

Coalesced specification module defining `Backtrack` contracts and `specs` matching
`Src.Backtrack.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Spatial footprint of `kissat_deactivate_variable(h, v, flag)`. -/
@[expose] def deactivateMem (p : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
  array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
  array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.heap hp ⋆
  array (t := i32) h.pos ps ⋆ array64 h.score sc

/-- Small-footprint contract for `kissat_deactivate_variable(h, v, flag)`:
no-op when `h.cur_vars ≤ v`, otherwise updates flags, unassigned count, VMTF queue links, and
VSIDS heap arrays while preserving array lengths and `FullHdr.cfg`. -/
@[expose] def kissatDeactivateVariableSpec : Spec [i64, i32, i32] [] :=
  fun (p, v, _flag, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl qp qn qs hp ps : List (BitVec 32))
      (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧
      2 * h.cur_vars.toNat ≤ vals.length ∧
      h.cur_vars.toNat ≤ fl.length ∧ h.cur_vars.toNat ≤ qp.length ∧
      h.cur_vars.toNat ≤ qn.length ∧ h.cur_vars.toNat ≤ qs.length ∧
      h.cur_vars.toNat ≤ hp.length ∧ h.cur_vars.toNat ≤ ps.length ∧
      h.cur_vars.toNat ≤ sc.length ∧
      (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) m ∧
      if h.cur_vars.toNat ≤ v.toNat then
        Q () m
      else
        ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
          let h' :=
            (((((h.set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
              qss').set_q_first qf').set_q_last ql').set_heap_len hl'
          fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
          hp'.length = hp.length → ps'.length = ps.length →
          (deactivateMem p h' vals fl' qp' qn' qs hp' ps' sc ⋆ R) m' → Q () m'

/-- Small-footprint specification for `kissat_assign_at_level(h, lit, rsn, alvl)`:
uses the `7`-array `AssignMem` footprint when no-op or `alvl ≠ 0`, and additionally owns the
`6` VMTF/VSIDS arrays (`AssignDeactExtraMem`) on an active `alvl = 0` deactivation call. -/
@[expose] def assignAtLevelSpec : Spec [i64, i32, i32, i32] [] :=
  fun (p, lit, rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vals ph : List (BitVec 8))
      (fl lvl rsns trl tpos : List (BitVec 32)) (R : Mem 64 → Prop),
      AssignOk h vals ph fl lvl rsns trl tpos ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vals[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32 then
        (AssignMem p h vals ph fl lvl rsns trl tpos ⋆ R) m ∧
        if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
            vals[lit.toNat]?.getD 0#8 ≠ 0#8 then
          Q () m
        else
          ∀ m', assignPostMem p h vals ph fl lvl rsns trl tpos lit rsn alvl R m' → Q () m'
      else
        ∃ (qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)),
          AssignDeactOk h qp qn qs hp ps sc ∧
          (AssignMem p h vals ph fl lvl rsns trl tpos ⋆
            AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R) m ∧
          ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
            fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
            hp'.length = hp.length → ps'.length = ps.length →
            assignPostLvl0Mem p h vals ph lvl rsns trl tpos lit
              unass' qsi' qss' qf' ql' hl' fl' qp' qn' qs hp' ps' sc R m' →
            Q () m'

/-- Small-footprint specification for `kissat_assign(h, lit, rsn)`:
delegates to `kissat_assign_at_level(h, lit, rsn, (u32)h.cur_level)`. -/
@[expose] def assignSpec : Spec [i64, i32, i32] [] :=
  fun (p, lit, rsn, ()) m Q _ =>
    ∃ (h : FullHdr) (vals ph : List (BitVec 8))
      (fl lvl rsns trl tpos : List (BitVec 32)) (R : Mem 64 → Prop),
      AssignOk h vals ph fl lvl rsns trl tpos ∧
      let alvl := BitVec.ofNat 32 h.cur_level.toNat
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vals[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32 then
        (AssignMem p h vals ph fl lvl rsns trl tpos ⋆ R) m ∧
        if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
            vals[lit.toNat]?.getD 0#8 ≠ 0#8 then
          Q () m
        else
          ∀ m', assignPostMem p h vals ph fl lvl rsns trl tpos lit rsn alvl R m' → Q () m'
      else
        ∃ (qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)),
          AssignDeactOk h qp qn qs hp ps sc ∧
          (AssignMem p h vals ph fl lvl rsns trl tpos ⋆
            AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R) m ∧
          ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
            fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
            hp'.length = hp.length → ps'.length = ps.length →
            assignPostLvl0Mem p h vals ph lvl rsns trl tpos lit
              unass' qsi' qss' qf' ql' hl' fl' qp' qn' qs hp' ps' sc R m' →
            Q () m'

/-- Small-footprint specification for `kissat_update_target_and_best_phases(h)`. -/
@[expose] def updateTargetAndBestPhasesSpec : Spec [i64] [] := fun (p, ()) m Q _ =>
  ∃ (h : FullHdr) (vals ptgt pbst : List (BitVec 8)) (R : Mem 64 → Prop),
    SavePhasesOk h vals ptgt pbst ∧
    (SavePhasesMem p h vals ptgt pbst ⋆ R) m ∧
    let doSave := h.probing = 0#64 ∧ h.stable ≠ 0#64
    let ass := savePhasesAssigned h
    let doTgt := decide (doSave ∧ h.target_assigned.toNat < ass.toNat)
    let doBst := decide (doSave ∧ h.best_assigned.toNat < ass.toNat)
    ∀ ptgt' pbst' m',
      SavePhasesArrPost h.cur_vars.toNat doTgt vals ptgt ptgt' →
      SavePhasesArrPost h.cur_vars.toNat doBst vals pbst pbst' →
      (SavePhasesMem p (savePhasesHdrSet h) vals ptgt' pbst' ⋆ R) m' → Q () m'

/-- Small-footprint specification for `kissat_backtrack_without_updating_phases(h, target_lvl)`. -/
@[expose] def backtrackWithoutUpdatingPhasesSpec : Spec [i64, i64] [] :=
  fun (p, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8))
      (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64))
      (R : Mem 64 → Prop),
      BacktrackRawOk h vals fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl ∧
      (BacktrackRawMem p h vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m ∧
      if h.cur_level.toNat ≤ target_lvl.toNat then
        Q () m
      else
        ∀ hl' unass' qsi' qss' te' prop'
          (vals' : List (BitVec 8)) (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)) m',
          let h' := backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' target_lvl
          BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps target_lvl
            hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' →
          (BacktrackRawMem p h' vals' fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc ⋆ R) m' →
          Q () m'

/-- Small-footprint specification for `kissat_backtrack(h, target_lvl)`. -/
@[expose] def backtrackSpec : Spec [i64, i64] [] :=
  fun (p, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vals ptgt pbst : List (BitVec 8))
      (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64))
      (R : Mem 64 → Prop),
      BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl ∧
      (BacktrackMem p h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m ∧
      if h.cur_level.toNat ≤ target_lvl.toNat then
        Q () m
      else
        ∀ ta' ba' hl' unass' qsi' qss' te' prop'
          (vals' ptgt' pbst' : List (BitVec 8)) (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32))
          m',
          let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
          BacktrackPost h vals ptgt pbst lvl rsns trl tpos ftrl hp ps target_lvl
            hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps' →
          (BacktrackMem p h' vals' ptgt' pbst' fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc ⋆ R)
            m' → Q () m'

/-- Small-footprint specification for `kissat_backtrack_after_conflict(h, target_lvl)`. -/
@[expose] def backtrackAfterConflictSpec : Spec [i64, i64] [] :=
  fun (p, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vals ptgt pbst : List (BitVec 8))
      (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64))
      (R : Mem 64 → Prop),
      BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl ∧
      (BacktrackMem p h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m ∧
      if h.cur_level.toNat ≤ target_lvl.toNat then
        Q () m
      else
        ∀ ta' ba' hl' unass' qsi' qss' te' prop'
          (vals' ptgt' pbst' : List (BitVec 8)) (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32))
          m',
          let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
          BacktrackPost h vals ptgt pbst lvl rsns trl tpos ftrl hp ps target_lvl
            hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps' →
          (BacktrackMem p h' vals' ptgt' pbst' fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc ⋆ R)
            m' → Q () m'

/-- Canonical `7`-row `SpecEntry` table matching `Src.Backtrack.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_deactivate_variable", [i64, i32, i32], [], kissatDeactivateVariableSpec, true⟩
  , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩
  , ⟨"kissat_assign", [i64, i32, i32], [], assignSpec, true⟩
  , ⟨"kissat_update_target_and_best_phases", [i64], [], updateTargetAndBestPhasesSpec, true⟩
  , ⟨"kissat_backtrack_without_updating_phases", [i64, i64], [],
      backtrackWithoutUpdatingPhasesSpec, true⟩
  , ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩
  , ⟨"kissat_backtrack_after_conflict", [i64, i64], [], backtrackAfterConflictSpec, true⟩
  ]

end LeanQbe.T.Examples.Kissat.Spec.Backtrack
