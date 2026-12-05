/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.Base
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_mark
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_sort_deduced_clause
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_literal
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_lower_literal
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_block
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_and_minimize_impl

/-!
# Canonical Upward-Only Specification Hub for `Minimize` (`Spec.Minimize`)

Re-exports all per-function `Minimize` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `mem_*`, and `has_*` (`0` `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Minimize

open LeanQbe.T

/-- Canonical `6`-row `SpecEntry` table matching `Src.Minimize.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_minimize_mark", [i64, i32, i8], [], kissatMinimizeMarkSpec, true⟩
  , ⟨"kissat_sort_deduced_clause", [i64], [], kissatSortDeducedClauseSpec, true⟩
  , ⟨"kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool],
      kissatMinimizeLiteralSpec, true⟩
  , ⟨"kissat_shrink_lower_literal", [i64, i32, i32], [.bool],
      kissatShrinkLowerLiteralSpec, true⟩
  , ⟨"kissat_shrink_block", [i64, i64, i64, i32, i64], [.bool],
      kissatShrinkBlockSpec, true⟩
  , ⟨"kissat_shrink_and_minimize_impl", [i64], [i64],
      kissatShrinkAndMinimizeImplSpec, true⟩
  ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem mem_kissat_minimize_mark :
    ⟨"kissat_minimize_mark", [i64, i32, i8], [], kissatMinimizeMarkSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_sort_deduced_clause :
    ⟨"kissat_sort_deduced_clause", [i64], [], kissatSortDeducedClauseSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_minimize_literal :
    ⟨"kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool],
      kissatMinimizeLiteralSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_shrink_lower_literal :
    ⟨"kissat_shrink_lower_literal", [i64, i32, i32], [.bool],
      kissatShrinkLowerLiteralSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_shrink_block :
    ⟨"kissat_shrink_block", [i64, i64, i64, i32, i64], [.bool],
      kissatShrinkBlockSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem mem_kissat_shrink_and_minimize_impl :
    ⟨"kissat_shrink_and_minimize_impl", [i64], [i64],
      kissatShrinkAndMinimizeImplSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_kissat_minimize_mark {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec :=
  Env.Sat.has h mem_kissat_minimize_mark kissatMinimizeMarkSpec_xfree

theorem has_kissat_sort_deduced_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sort_deduced_clause" kissatSortDeducedClauseSpec :=
  Env.Sat.has h mem_kissat_sort_deduced_clause kissatSortDeducedClauseSpec_xfree

theorem has_kissat_minimize_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec :=
  Env.Sat.has h mem_kissat_minimize_literal kissatMinimizeLiteralSpec_xfree

theorem has_kissat_shrink_lower_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec :=
  Env.Sat.has h mem_kissat_shrink_lower_literal kissatShrinkLowerLiteralSpec_xfree

theorem has_kissat_shrink_block {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_shrink_block" kissatShrinkBlockSpec :=
  Env.Sat.has h mem_kissat_shrink_block kissatShrinkBlockSpec_xfree

theorem has_kissat_shrink_and_minimize_impl {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_shrink_and_minimize_impl" kissatShrinkAndMinimizeImplSpec :=
  Env.Sat.has h mem_kissat_shrink_and_minimize_impl kissatShrinkAndMinimizeImplSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Minimize
