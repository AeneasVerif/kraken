/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_collect_occurrences
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_generate_resolvent_pair
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_weaken_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_commit_resolvents
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_extend_need
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_weaken_unit
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variable
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variable_score
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_push
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_pop
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_collect_neighbors
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variables
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Eliminate` (`Spec.Eliminate`)

Re-exports all `16` per-function `Eliminate` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Eliminate.fns` 1-to-1 (`16` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_bve_collect_occurrences", [i64, i32, i64, i32], [i32],
      bveCollectOccurrencesSpec, true⟩
  , ⟨"kissat_generate_resolvent_pair", [i64, i32, i32, i32], [.bool],
      generateResolventPairSpec, true⟩
  , ⟨"kissat_bve_weaken_clauses", [i64, i32, i32, i32], [.bool],
      bveWeakenClausesSpec, true⟩
  , ⟨"kissat_bve_commit_resolvents", [i64, i64, i64], [i64],
      bveCommitResolventsSpec, true⟩
  , ⟨"kissat_bve_extend_need", [i64, i32, i32], [i64],
      bveExtendNeedSpec, true⟩
  , ⟨"kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool],
      bveWeakenUnitSpec, true⟩
  , ⟨"kissat_eliminate_variable", [i64, i32], [i64],
      eliminateVariableSpec, true⟩
  , ⟨"kissat_eliminate_variable_score", [i64, i32], [i64],
      eliminateVariableScoreSpec, true⟩
  , ⟨"kissat_elim_heap_up", [i64, i64, i32], [],
      elimHeapUpSpec, true⟩
  , ⟨"kissat_elim_heap_down", [i64, i64, i32], [],
      elimHeapDownSpec, true⟩
  , ⟨"kissat_elim_heap_push", [i64, i64, i32], [i64],
      elimHeapPushSpec, true⟩
  , ⟨"kissat_elim_heap_pop", [i64, i64], [i32],
      elimHeapPopSpec, true⟩
  , ⟨"kissat_elim_collect_neighbors", [i64, i32], [i64],
      elimCollectNeighborsSpec, true⟩
  , ⟨"kissat_eliminate_variables", [i64, i64], [i64],
      eliminateVariablesSpec, true⟩
  , ⟨"kissat_has_elim_candidates", [i64], [.bool],
      hasElimCandidatesSpec, true⟩
  , ⟨"kissat_eliminate", [i64, .bool], [i64],
      eliminateSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact bveCollectOccurrencesSpec_xfree
  · exact generateResolventPairSpec_xfree
  · exact bveWeakenClausesSpec_xfree
  · exact bveCommitResolventsSpec_xfree
  · exact bveExtendNeedSpec_xfree
  · exact bveWeakenUnitSpec_xfree
  · exact eliminateVariableSpec_xfree
  · exact eliminateVariableScoreSpec_xfree
  · exact elimHeapUpSpec_xfree
  · exact elimHeapDownSpec_xfree
  · exact elimHeapPushSpec_xfree
  · exact elimHeapPopSpec_xfree
  · exact elimCollectNeighborsSpec_xfree
  · exact eliminateVariablesSpec_xfree
  · exact hasElimCandidatesSpec_xfree
  · exact eliminateSpec_xfree

private theorem mem_has_specs {Γ : Env} (h : Γ.Sat specs) {nm : Sym} {as bs : List Ty}
    {sp : Spec as bs} (hmem : (⟨nm, as, bs, sp, true⟩ : SpecEntry) ∈ specs)
    (hx : sp.XFree) : Γ.Has nm sp :=
  Env.Sat.has h hmem hx

theorem has_kissat_bve_collect_occurrences {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec :=
  mem_has_specs h (by simp [specs]) bveCollectOccurrencesSpec_xfree

theorem has_kissat_generate_resolvent_pair {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_generate_resolvent_pair" generateResolventPairSpec :=
  mem_has_specs h (by simp [specs]) generateResolventPairSpec_xfree

theorem has_kissat_bve_weaken_clauses {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bve_weaken_clauses" bveWeakenClausesSpec :=
  mem_has_specs h (by simp [specs]) bveWeakenClausesSpec_xfree

theorem has_kissat_bve_commit_resolvents {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bve_commit_resolvents" bveCommitResolventsSpec :=
  mem_has_specs h (by simp [specs]) bveCommitResolventsSpec_xfree

theorem has_kissat_bve_extend_need {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec :=
  mem_has_specs h (by simp [specs]) bveExtendNeedSpec_xfree

theorem has_kissat_bve_weaken_unit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bve_weaken_unit" bveWeakenUnitSpec :=
  mem_has_specs h (by simp [specs]) bveWeakenUnitSpec_xfree

theorem has_kissat_eliminate_variable {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_eliminate_variable" eliminateVariableSpec :=
  mem_has_specs h (by simp [specs]) eliminateVariableSpec_xfree

theorem has_kissat_eliminate_variable_score {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_eliminate_variable_score" eliminateVariableScoreSpec :=
  mem_has_specs h (by simp [specs]) eliminateVariableScoreSpec_xfree

theorem has_kissat_elim_heap_up {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_elim_heap_up" elimHeapUpSpec :=
  mem_has_specs h (by simp [specs]) elimHeapUpSpec_xfree

theorem has_kissat_elim_heap_down {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_elim_heap_down" elimHeapDownSpec :=
  mem_has_specs h (by simp [specs]) elimHeapDownSpec_xfree

theorem has_kissat_elim_heap_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_elim_heap_push" elimHeapPushSpec :=
  mem_has_specs h (by simp [specs]) elimHeapPushSpec_xfree

theorem has_kissat_elim_heap_pop {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec :=
  mem_has_specs h (by simp [specs]) elimHeapPopSpec_xfree

theorem has_kissat_elim_collect_neighbors {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_elim_collect_neighbors" elimCollectNeighborsSpec :=
  mem_has_specs h (by simp [specs]) elimCollectNeighborsSpec_xfree

theorem has_kissat_eliminate_variables {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_eliminate_variables" eliminateVariablesSpec :=
  mem_has_specs h (by simp [specs]) eliminateVariablesSpec_xfree

theorem has_kissat_has_elim_candidates {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_has_elim_candidates" hasElimCandidatesSpec :=
  mem_has_specs h (by simp [specs]) hasElimCandidatesSpec_xfree

theorem has_kissat_eliminate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_eliminate" eliminateSpec :=
  mem_has_specs h (by simp [specs]) eliminateSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
