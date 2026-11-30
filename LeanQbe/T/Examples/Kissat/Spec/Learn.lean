/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_determine_new_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_one_literal_on_conflict_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_eagerly_subsume_last_learned
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_learn_clause
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Learn` (`Spec.Learn`)

Re-exports all `4` per-function `Learn` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Learn

open LeanQbe.T

/-- Canonical `4`-row `SpecEntry` table matching `Src.Learn.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_determine_new_level", [i64, i64], [i64], detNewLevelSpec, true⟩
  , ⟨"kissat_one_literal_on_conflict_level", [i64], [i64], oneLitConflSpec, true⟩
  , ⟨"kissat_eagerly_subsume_last_learned", [i64, i64], [], eagerSubsumeSpec, true⟩
  , ⟨"kissat_learn_clause", [i64, i64], [i64], learnClauseSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact detNewLevelSpec_xfree
  · exact oneLitConflSpec_xfree
  · exact eagerSubsumeSpec_xfree
  · exact learnClauseSpec_xfree

theorem mem_kissat_determine_new_level :
    ⟨"kissat_determine_new_level", [i64, i64], [i64], detNewLevelSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_one_literal_on_conflict_level :
    ⟨"kissat_one_literal_on_conflict_level", [i64], [i64], oneLitConflSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_eagerly_subsume_last_learned :
    ⟨"kissat_eagerly_subsume_last_learned", [i64, i64], [], eagerSubsumeSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_learn_clause :
    ⟨"kissat_learn_clause", [i64, i64], [i64], learnClauseSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_kissat_determine_new_level {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_determine_new_level" detNewLevelSpec :=
  Env.Sat.has h mem_kissat_determine_new_level detNewLevelSpec_xfree

theorem has_kissat_one_literal_on_conflict_level {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_one_literal_on_conflict_level" oneLitConflSpec :=
  Env.Sat.has h mem_kissat_one_literal_on_conflict_level oneLitConflSpec_xfree

theorem has_kissat_eagerly_subsume_last_learned {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_eagerly_subsume_last_learned" eagerSubsumeSpec :=
  Env.Sat.has h mem_kissat_eagerly_subsume_last_learned eagerSubsumeSpec_xfree

theorem has_kissat_learn_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_learn_clause" learnClauseSpec :=
  Env.Sat.has h mem_kissat_learn_clause learnClauseSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Learn
