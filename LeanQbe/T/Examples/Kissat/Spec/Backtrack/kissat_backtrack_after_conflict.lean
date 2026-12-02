/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base

/-!
# Canonical Small-Footprint Spec for `kissat_backtrack_after_conflict`

(`Spec/Backtrack/kissat_backtrack_after_conflict.lean`, `0` `Src.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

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

end LeanQbe.T.Examples.Kissat.Spec.Backtrack
