/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base

/-!
# Canonical Small-Footprint Spec for `kissat_update_target_and_best_phases`

(`Spec/Backtrack/kissat_update_target_and_best_phases.lean`, `0` `Src.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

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

end LeanQbe.T.Examples.Kissat.Spec.Backtrack
