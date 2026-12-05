/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.Base
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_reduce_literal
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_less
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_sort_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_reduction
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Transitive` (`Spec.Transitive`)

Re-exports all `4` per-function `Transitive` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Transitive

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Transitive.fns` 1-to-1 (`4` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool],
      transitiveReduceLiteralSpec, true⟩
  , ⟨"kissat_transitive_less", [i64, i32, i32], [.bool], transitiveLessSpec, true⟩
  , ⟨"kissat_transitive_sort_candidates", [i64, i64], [],
      transitiveSortCandidatesSpec, true⟩
  , ⟨"kissat_transitive_reduction", [i64, i64], [i64],
      transitiveReductionSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact transitiveReduceLiteralSpec_xfree
  · exact transitiveLessSpec_xfree
  · exact transitiveSortCandidatesSpec_xfree
  · exact transitiveReductionSpec_xfree

theorem mem_kissat_transitive_reduce_literal :
    ⟨"kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool],
      transitiveReduceLiteralSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_transitive_less :
    ⟨"kissat_transitive_less", [i64, i32, i32], [.bool], transitiveLessSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_transitive_sort_candidates :
    ⟨"kissat_transitive_sort_candidates", [i64, i64], [],
      transitiveSortCandidatesSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_transitive_reduction :
    ⟨"kissat_transitive_reduction", [i64, i64], [i64],
      transitiveReductionSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_kissat_transitive_reduce_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_transitive_reduce_literal" transitiveReduceLiteralSpec :=
  Env.Sat.has h mem_kissat_transitive_reduce_literal transitiveReduceLiteralSpec_xfree

theorem has_kissat_transitive_less {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_transitive_less" transitiveLessSpec :=
  Env.Sat.has h mem_kissat_transitive_less transitiveLessSpec_xfree

theorem has_kissat_transitive_sort_candidates {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_transitive_sort_candidates" transitiveSortCandidatesSpec :=
  Env.Sat.has h mem_kissat_transitive_sort_candidates transitiveSortCandidatesSpec_xfree

theorem has_kissat_transitive_reduction {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_transitive_reduction" transitiveReductionSpec :=
  Env.Sat.has h mem_kissat_transitive_reduction transitiveReductionSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Transitive
