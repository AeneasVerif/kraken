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
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_update_target_and_best_phases
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack_without_updating_phases
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack_after_conflict
public import LeanQbe.T.Logic.CanonicalEnv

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
open LeanQbe.T.Examples.Kissat.Src.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Backtrack

/-- Canonical upstream dependency table (`Spec.Heap.specs` for `kissat_push_heap`). -/
@[expose] public def deps : List SpecEntry := Spec.Heap.specs

public theorem kissatDeactivateVariableSpec_xfree : kissatDeactivateVariableSpec.XFree := by
  xfree
public theorem assignAtLevelSpec_xfree : assignAtLevelSpec.XFree := by xfree
public theorem assignSpec_xfree : assignSpec.XFree := by xfree
public theorem updateTargetAndBestPhasesSpec_xfree : updateTargetAndBestPhasesSpec.XFree := by
  xfree
public theorem backtrackWithoutUpdatingPhasesSpec_xfree :
    backtrackWithoutUpdatingPhasesSpec.XFree := by
  xfree
public theorem backtrackSpec_xfree : backtrackSpec.XFree := by xfree
public theorem backtrackAfterConflictSpec_xfree : backtrackAfterConflictSpec.XFree := by xfree

public theorem specs_nodup : (Spec.Backtrack.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Backtrack.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Backtrack.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.Backtrack.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> xfree

public theorem specs_sigs :
    Spec.Backtrack.specs.map SpecEntry.sig = Src.Backtrack.fns.map Fn.sig := by
  decide

public theorem mem_kissat_deactivate_variable :
    ⟨"kissat_deactivate_variable", [i64, i32, i32], [], kissatDeactivateVariableSpec, true⟩ ∈
      Spec.Backtrack.specs := by
  simp [Spec.Backtrack.specs]

public theorem mem_kissat_assign_at_level :
    ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩ ∈
      Spec.Backtrack.specs := by
  simp [Spec.Backtrack.specs]

public theorem mem_kissat_assign :
    ⟨"kissat_assign", [i64, i32, i32], [], assignSpec, true⟩ ∈ Spec.Backtrack.specs := by
  simp [Spec.Backtrack.specs]

public theorem mem_kissat_update_target_and_best_phases :
    ⟨"kissat_update_target_and_best_phases", [i64], [], updateTargetAndBestPhasesSpec, true⟩ ∈
      Spec.Backtrack.specs := by
  simp [Spec.Backtrack.specs]

public theorem mem_kissat_backtrack_without_updating_phases :
    ⟨"kissat_backtrack_without_updating_phases", [i64, i64], [],
      backtrackWithoutUpdatingPhasesSpec, true⟩ ∈ Spec.Backtrack.specs := by
  simp [Spec.Backtrack.specs]

public theorem mem_kissat_backtrack :
    ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩ ∈ Spec.Backtrack.specs := by
  simp [Spec.Backtrack.specs]

public theorem mem_kissat_backtrack_after_conflict :
    ⟨"kissat_backtrack_after_conflict", [i64, i64], [],
      backtrackAfterConflictSpec, true⟩ ∈ Spec.Backtrack.specs := by
  simp [Spec.Backtrack.specs]

public theorem has_kissat_deactivate_variable {Γ : Env} (h : Γ.Sat Spec.Backtrack.specs) :
    Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec :=
  Env.Sat.has h mem_kissat_deactivate_variable kissatDeactivateVariableSpec_xfree

public theorem has_kissat_assign_at_level {Γ : Env} (h : Γ.Sat Spec.Backtrack.specs) :
    Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
  Env.Sat.has h mem_kissat_assign_at_level assignAtLevelSpec_xfree

public theorem has_kissat_assign {Γ : Env} (h : Γ.Sat Spec.Backtrack.specs) :
    Γ.Has "kissat_assign" assignSpec :=
  Env.Sat.has h mem_kissat_assign assignSpec_xfree

public theorem has_kissat_update_target_and_best_phases {Γ : Env}
    (h : Γ.Sat Spec.Backtrack.specs) :
    Γ.Has "kissat_update_target_and_best_phases" updateTargetAndBestPhasesSpec :=
  Env.Sat.has h mem_kissat_update_target_and_best_phases updateTargetAndBestPhasesSpec_xfree

public theorem has_kissat_backtrack_without_updating_phases {Γ : Env}
    (h : Γ.Sat Spec.Backtrack.specs) :
    Γ.Has "kissat_backtrack_without_updating_phases" backtrackWithoutUpdatingPhasesSpec :=
  Env.Sat.has h mem_kissat_backtrack_without_updating_phases
    backtrackWithoutUpdatingPhasesSpec_xfree

public theorem has_kissat_backtrack {Γ : Env} (h : Γ.Sat Spec.Backtrack.specs) :
    Γ.Has "kissat_backtrack" backtrackSpec :=
  Env.Sat.has h mem_kissat_backtrack backtrackSpec_xfree

public theorem has_kissat_backtrack_after_conflict {Γ : Env} (h : Γ.Sat Spec.Backtrack.specs) :
    Γ.Has "kissat_backtrack_after_conflict" backtrackAfterConflictSpec :=
  Env.Sat.has h mem_kissat_backtrack_after_conflict backtrackAfterConflictSpec_xfree

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Backtrack.fns`. -/
public theorem cert : SegCert deps Src.Backtrack.fns Spec.Backtrack.specs := by
  intro Γ hdeps hrows
  have hUp := has_kissat_bubble_up hdeps
  have hDown := has_kissat_bubble_down hdeps
  have hDeact := has_kissat_deactivate_variable hrows
  have hAssignAt := has_kissat_assign_at_level hrows
  have hPush := has_kissat_push_heap hdeps
  have hSave := has_kissat_update_target_and_best_phases hrows
  have hBtRaw := has_kissat_backtrack_without_updating_phases hrows
  unfold Src.Backtrack.fns Spec.Backtrack.specs
  exact ⟨SpecEntry.Impl.of (kissat_deactivate_variable_wp Γ hUp hDown),
         SpecEntry.Impl.of (kissat_assign_at_level_wp Γ hDeact),
         SpecEntry.Impl.of (kissat_assign_wp Γ hAssignAt),
         SpecEntry.Impl.of (kissat_update_target_and_best_phases_wp Γ),
         SpecEntry.Impl.of (kissat_backtrack_without_updating_phases_wp Γ hPush),
         SpecEntry.Impl.of (kissat_backtrack_wp Γ hSave hBtRaw),
         SpecEntry.Impl.of (kissat_backtrack_after_conflict_wp Γ hSave hBtRaw),
         ⟨⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
