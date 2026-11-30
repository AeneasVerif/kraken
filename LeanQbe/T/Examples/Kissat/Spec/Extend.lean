/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.Base
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_weaken_binary
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_weaken_clause
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend_stack
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_unpermute_model
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend

/-!
# Canonical Upward-Only Specification Hub for `Extend` (`Spec.Extend`)

Re-exports all per-function `Extend` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (zero `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Extend

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Extend.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_weaken_binary", [i64, i32, i32], [.bool], weakenBinarySpec, true⟩
  , ⟨"kissat_weaken_clause", [i64, i32, i32], [.bool], weakenClauseSpec, true⟩
  , ⟨"kissat_extend_stack", [i64], [], extendStackSpec, true⟩
  , ⟨"kissat_unpermute_model", [i64], [], unpermuteModelSpec, true⟩
  , ⟨"kissat_extend", [i64], [], extendSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, e.spec.XFree := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact weakenBinarySpec_xfree
  · exact weakenClauseSpec_xfree
  · exact extendStackSpec_xfree
  · exact unpermuteModelSpec_xfree
  · exact extendSpec_xfree

theorem mem_kissat_weaken_binary :
    ⟨"kissat_weaken_binary", [i64, i32, i32], [.bool], weakenBinarySpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_weaken_clause :
    ⟨"kissat_weaken_clause", [i64, i32, i32], [.bool], weakenClauseSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_extend_stack :
    ⟨"kissat_extend_stack", [i64], [], extendStackSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_unpermute_model :
    ⟨"kissat_unpermute_model", [i64], [], unpermuteModelSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_extend :
    ⟨"kissat_extend", [i64], [], extendSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_kissat_weaken_binary {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_weaken_binary" weakenBinarySpec :=
  Env.Sat.has h mem_kissat_weaken_binary weakenBinarySpec_xfree

theorem has_kissat_weaken_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_weaken_clause" weakenClauseSpec :=
  Env.Sat.has h mem_kissat_weaken_clause weakenClauseSpec_xfree

theorem has_kissat_extend_stack {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_extend_stack" extendStackSpec :=
  Env.Sat.has h mem_kissat_extend_stack extendStackSpec_xfree

theorem has_kissat_unpermute_model {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_unpermute_model" unpermuteModelSpec :=
  Env.Sat.has h mem_kissat_unpermute_model unpermuteModelSpec_xfree

theorem has_kissat_extend {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_extend" extendSpec :=
  Env.Sat.has h mem_kissat_extend extendSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Extend
