/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_count_occurrences
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_opts
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_extended
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_cong
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_nosort
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_mode
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate_literal
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate_unit
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_flush_units
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_forward_mark_removed_clause
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Dense` (`Spec.Dense`)

Re-exports all `12` per-function `Dense` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Dense.fns` 1-to-1 (`12` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_count_occurrences", [i64, i32, i64], [i64], countOccurrencesSpec, true⟩
  , ⟨"kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool],
      enterDenseModeOptsSpec, true⟩
  , ⟨"kissat_enter_dense_mode_extended", [i64, .bool], [.bool],
      enterDenseModeExtendedSpec, true⟩
  , ⟨"kissat_enter_dense_mode_cong", [i64], [.bool], enterDenseModeCongSpec, true⟩
  , ⟨"kissat_enter_dense_mode", [i64], [.bool], enterDenseModeSpec, true⟩
  , ⟨"kissat_resume_sparse_nosort", [i64], [i64], resumeSparseNosortSpec, true⟩
  , ⟨"kissat_resume_sparse_mode", [i64], [i64], resumeSparseModeSpec, true⟩
  , ⟨"kissat_dense_propagate_literal", [i64, i32], [.bool], densePropagateLiteralSpec, true⟩
  , ⟨"kissat_dense_propagate", [i64], [.bool], densePropagateSpec, true⟩
  , ⟨"kissat_dense_propagate_unit", [i64, i32], [.bool], densePropagateUnitSpec, true⟩
  , ⟨"kissat_dense_flush_units", [i64], [.bool], denseFlushUnitsSpec, true⟩
  , ⟨"kissat_forward_mark_removed_clause", [i64, i32], [],
      forwardMarkRemovedClauseSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact countOccurrencesSpec_xfree
  · exact enterDenseModeOptsSpec_xfree
  · exact enterDenseModeExtendedSpec_xfree
  · exact enterDenseModeCongSpec_xfree
  · exact enterDenseModeSpec_xfree
  · exact resumeSparseNosortSpec_xfree
  · exact resumeSparseModeSpec_xfree
  · exact densePropagateLiteralSpec_xfree
  · exact densePropagateSpec_xfree
  · exact densePropagateUnitSpec_xfree
  · exact denseFlushUnitsSpec_xfree
  · exact forwardMarkRemovedClauseSpec_xfree

theorem mem_kissat_count_occurrences :
    ⟨"kissat_count_occurrences", [i64, i32, i64], [i64], countOccurrencesSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_enter_dense_mode_opts :
    ⟨"kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool],
      enterDenseModeOptsSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_enter_dense_mode_extended :
    ⟨"kissat_enter_dense_mode_extended", [i64, .bool], [.bool],
      enterDenseModeExtendedSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_enter_dense_mode_cong :
    ⟨"kissat_enter_dense_mode_cong", [i64], [.bool], enterDenseModeCongSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_enter_dense_mode :
    ⟨"kissat_enter_dense_mode", [i64], [.bool], enterDenseModeSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem mem_kissat_resume_sparse_nosort :
    ⟨"kissat_resume_sparse_nosort", [i64], [i64], resumeSparseNosortSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem mem_kissat_resume_sparse_mode :
    ⟨"kissat_resume_sparse_mode", [i64], [i64], resumeSparseModeSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem mem_kissat_dense_propagate_literal :
    ⟨"kissat_dense_propagate_literal", [i64, i32], [.bool],
      densePropagateLiteralSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem mem_kissat_dense_propagate :
    ⟨"kissat_dense_propagate", [i64], [.bool], densePropagateSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    List.mem_cons_self)))))))

theorem mem_kissat_dense_propagate_unit :
    ⟨"kissat_dense_propagate_unit", [i64, i32], [.bool], densePropagateUnitSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    List.mem_cons_self))))))))

theorem mem_kissat_dense_flush_units :
    ⟨"kissat_dense_flush_units", [i64], [.bool], denseFlushUnitsSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    List.mem_cons_self)))))))))

theorem mem_kissat_forward_mark_removed_clause :
    ⟨"kissat_forward_mark_removed_clause", [i64, i32], [],
      forwardMarkRemovedClauseSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ List.mem_cons_self))))))))))

theorem has_kissat_count_occurrences {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_count_occurrences" countOccurrencesSpec :=
  Env.Sat.has h mem_kissat_count_occurrences countOccurrencesSpec_xfree

theorem has_kissat_enter_dense_mode_opts {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_enter_dense_mode_opts" enterDenseModeOptsSpec :=
  Env.Sat.has h mem_kissat_enter_dense_mode_opts enterDenseModeOptsSpec_xfree

theorem has_kissat_enter_dense_mode_extended {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_enter_dense_mode_extended" enterDenseModeExtendedSpec :=
  Env.Sat.has h mem_kissat_enter_dense_mode_extended enterDenseModeExtendedSpec_xfree

theorem has_kissat_enter_dense_mode_cong {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_enter_dense_mode_cong" enterDenseModeCongSpec :=
  Env.Sat.has h mem_kissat_enter_dense_mode_cong enterDenseModeCongSpec_xfree

theorem has_kissat_enter_dense_mode {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_enter_dense_mode" enterDenseModeSpec :=
  Env.Sat.has h mem_kissat_enter_dense_mode enterDenseModeSpec_xfree

theorem has_kissat_resume_sparse_nosort {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_resume_sparse_nosort" resumeSparseNosortSpec :=
  Env.Sat.has h mem_kissat_resume_sparse_nosort resumeSparseNosortSpec_xfree

theorem has_kissat_resume_sparse_mode {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_resume_sparse_mode" resumeSparseModeSpec :=
  Env.Sat.has h mem_kissat_resume_sparse_mode resumeSparseModeSpec_xfree

theorem has_kissat_dense_propagate_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_dense_propagate_literal" densePropagateLiteralSpec :=
  Env.Sat.has h mem_kissat_dense_propagate_literal densePropagateLiteralSpec_xfree

theorem has_kissat_dense_propagate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_dense_propagate" densePropagateSpec :=
  Env.Sat.has h mem_kissat_dense_propagate densePropagateSpec_xfree

theorem has_kissat_dense_propagate_unit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_dense_propagate_unit" densePropagateUnitSpec :=
  Env.Sat.has h mem_kissat_dense_propagate_unit densePropagateUnitSpec_xfree

theorem has_kissat_dense_flush_units {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_dense_flush_units" denseFlushUnitsSpec :=
  Env.Sat.has h mem_kissat_dense_flush_units denseFlushUnitsSpec_xfree

theorem has_kissat_forward_mark_removed_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec :=
  Env.Sat.has h mem_kissat_forward_mark_removed_clause forwardMarkRemovedClauseSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Dense
