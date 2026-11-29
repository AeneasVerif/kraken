/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Wp0
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Wp1
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Wp2
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Segment Certificate for `Kissat.Src.Backtrack` (`Proof.Backtrack.Cert`)

Establishes `SegCert Heap.Spec.specs Src.Backtrack.fns Backtrack.Spec.specs` using `CanonicalEnv`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Backtrack

/-- Canonical segment certificate for `Kissat.Src.Backtrack` (`6` functions, `deps = Heap`). -/
theorem cert : SegCert Spec.deps Src.Backtrack.fns Spec.specs := fun Γ hDeps hSat => by
  have hHeapPush := Heap.Spec.has_kissat_push_heap hDeps
  have hAssignLvl := Spec.has_kissat_assign_at_level hSat
  have hSave := Spec.has_kissat_update_target_and_best_phases hSat
  have hRaw := Spec.has_kissat_backtrack_without_updating_phases hSat
  refine ⟨⟨⟨rfl, rfl, rfl⟩, kissat_assign_at_level_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_assign_wp Γ hAssignLvl⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_update_target_and_best_phases_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_backtrack_without_updating_phases_wp Γ hSave hHeapPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_backtrack_wp Γ hSave hRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_backtrack_after_conflict_wp Γ hSave hRaw⟩, trivial⟩

end LeanQbe.T.Examples.Kissat.Proof.Backtrack
