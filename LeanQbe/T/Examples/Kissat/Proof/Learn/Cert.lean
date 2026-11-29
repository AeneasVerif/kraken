/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Learn.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
import LeanQbe.T.Examples.Kissat.Proof.Learn.WpDetNewLevel
import LeanQbe.T.Examples.Kissat.Proof.Learn.WpOneLit
import LeanQbe.T.Examples.Kissat.Proof.Learn.WpEagerSub
import LeanQbe.T.Examples.Kissat.Proof.Learn.WpLearnClause

/-!
# Segment Certificate for `Kissat.Src.Learn` (`Proof.Learn.Cert`)

Establishes `SegCert deps Src.Learn.fns Learn.Spec.specs` using `CanonicalEnv`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Learn

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proof
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Lib

/-- Canonical upstream specification dependencies for `Src.Learn.fns` (`8` externs across
`Backtrack`, `Clause`, `Reduce`, `Watch`). -/
@[expose] def deps : List SpecEntry :=
  Backtrack.Spec.specs ++ Clause.Spec.specs ++ Reduce.Spec.specs ++ Watch.Spec.specs

theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.Learn.fns.map Fn.sig := rfl

theorem specs_nodup : (Spec.specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : ∀ e ∈ Spec.specs, e.noExit = true := by
  intro e he
  simp only [Spec.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

/-- Canonical segment certificate for `Kissat.Src.Learn` (`4` functions). -/
theorem cert : SegCert deps Src.Learn.fns Spec.specs := fun Γ hDeps hSat => by
  have hBtSpecs := hDeps.left.left.left
  have hClauseSpecs := hDeps.left.left.right
  have hReduceSpecs := hDeps.left.right
  have hWatchSpecs := hDeps.right
  have hDnl : Γ.Has "kissat_determine_new_level" Spec.detNewLevelSpec :=
    SpecTable.has_at hSat 0 rfl (by unfold Spec.detNewLevelSpec; exact FullContract.toSpec_xfree _)
  have hEsub : Γ.Has "kissat_eagerly_subsume_last_learned" Spec.eagerSubsumeSpec :=
    SpecTable.has_at hSat 2 rfl (by unfold Spec.eagerSubsumeSpec; exact FullContract.toSpec_xfree _)
  have hBt := Backtrack.Spec.has_kissat_backtrack_after_conflict hBtSpecs
  have hAsgn := Backtrack.Spec.has_kissat_assign_at_level hBtSpecs
  have hAddCl := Clause.Spec.has_kissat_new_clause hClauseSpecs
  have hRedM6 : Γ.Has "kissat_reduce" Reduce.Spec.reduceSpec :=
    SpecTable.has_at hReduceSpecs 3 rfl
      (by unfold Reduce.Spec.reduceSpec; exact M6HdrCfgContract.toSpec_xfree _)
  have hRedPurge : Γ.Has "kissat_reduce_purge" Reduce.Spec.reducePurgeSpec :=
    SpecTable.has_at hReduceSpecs 4 rfl
      (by unfold Reduce.Spec.reducePurgeSpec; exact M6HdrContract.toSpec_xfree _)
  have hDefrag := Watch.Spec.has_kissat_defrag_vectors hWatchSpecs
  have hUnw := Watch.Spec.has_kissat_unwatch_large hWatchSpecs
  have hPush := Watch.Spec.has_kissat_push_watch hWatchSpecs
  unfold Src.Learn.fns Spec.specs
  refine ⟨⟨⟨rfl, rfl, rfl⟩, kissat_determine_new_level_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_one_literal_on_conflict_level_wp Γ hDefrag hDnl hBt hAsgn hUnw hPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_eagerly_subsume_last_learned_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      kissat_learn_clause_wp Γ hBt hAsgn hDnl hDefrag hRedM6 hRedPurge hAddCl hEsub⟩,
    trivial⟩

end LeanQbe.T.Examples.Kissat.Proof.Learn
