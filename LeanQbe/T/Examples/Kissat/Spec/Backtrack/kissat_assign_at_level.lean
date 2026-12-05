/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base

/-!
# Canonical Small-Footprint Spec for `kissat_assign_at_level`

(`Spec/Backtrack/kissat_assign_at_level.lean`, `0` `Src.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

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

end LeanQbe.T.Examples.Kissat.Spec.Backtrack
