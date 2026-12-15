/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_deactivate_variable
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_assign_at_level
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_assign
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_update_target_and_best_phases
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack_without_updating_phases
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack_after_conflict

/-!
# Canonical FrameCalc Certification Hub for `Backtrack` (`Proofs.Backtrack`)

Collects all `7` per-function FrameCalc WP proofs in `Proofs.Backtrack.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`)
into `cert : SegCert deps Src.Backtrack.fns Spec.Backtrack.specs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Backtrack

/-- Canonical upstream dependency table (`Spec.Heap.specs` for `kissat_push_heap`). -/
@[expose] public def deps : List SpecEntry := Spec.Heap.specs

public theorem specs_nodup : (Spec.Backtrack.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Backtrack.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Backtrack.specs.map SpecEntry.sig = Src.Backtrack.fns.map Fn.sig := by
  decide

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Backtrack.fns`. -/
public theorem cert : SegCert deps Src.Backtrack.fns Spec.Backtrack.specs := by
  intro Γ hdeps hrows
  have hUp : Γ.Has "kissat_bubble_up" Spec.Heap.bubbleUpSpec :=
    SpecTable.has_at hdeps 0 rfl (by xfree)
  have hDown : Γ.Has "kissat_bubble_down" Spec.Heap.bubbleDownSpec :=
    SpecTable.has_at hdeps 1 rfl (fun _ _ _ _ _ h => h)
  have hPush := SpecTable.has_at hdeps 2 rfl (fun _ _ _ _ _ h => h)
  have hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hAssignAt : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hSave : Γ.Has "kissat_update_target_and_best_phases" updateTargetAndBestPhasesSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  have hBtRaw : Γ.Has "kissat_backtrack_without_updating_phases"
      backtrackWithoutUpdatingPhasesSpec :=
    SpecTable.has_at hrows 4 rfl (by xfree)
  unfold Src.Backtrack.fns Spec.Backtrack.specs
  exact ⟨SpecEntry.Impl.of (kissat_deactivate_variable_wp Γ hUp hDown),
         SpecEntry.Impl.of (kissat_assign_at_level_wp Γ hDeact),
         SpecEntry.Impl.of (kissat_assign_wp Γ hAssignAt),
         SpecEntry.Impl.of (kissat_update_target_and_best_phases_wp Γ),
         SpecEntry.Impl.of (kissat_backtrack_without_updating_phases_wp Γ hPush),
         SpecEntry.Impl.of (kissat_backtrack_wp Γ hSave hBtRaw),
         SpecEntry.Impl.of (kissat_backtrack_after_conflict_wp Γ hSave hBtRaw),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Backtrack.fns, Spec.Backtrack.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
