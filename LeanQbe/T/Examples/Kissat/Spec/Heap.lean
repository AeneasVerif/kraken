/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.Base
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_up
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_pop_heap

/-!
# Canonical Upward-Only Specification Hub for `Heap` (`Spec.Heap`)

Re-exports all per-function `Heap` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `mem_*`, and `has_*` (zero `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Heap

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Heap.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_bubble_up", [i64, i32], [], bubbleUpSpec, true⟩
  , ⟨"kissat_bubble_down", [i64, i32], [], bubbleDownSpec, true⟩
  , ⟨"kissat_push_heap", [i64, i32], [], pushHeapSpec, true⟩
  , ⟨"kissat_pop_heap", [i64], [i64], popHeapSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem mem_kissat_bubble_up :
    ⟨"kissat_bubble_up", [i64, i32], [], bubbleUpSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_bubble_down :
    ⟨"kissat_bubble_down", [i64, i32], [], bubbleDownSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_push_heap :
    ⟨"kissat_push_heap", [i64, i32], [], pushHeapSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_pop_heap :
    ⟨"kissat_pop_heap", [i64], [i64], popHeapSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_kissat_bubble_up {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bubble_up" bubbleUpSpec :=
  Env.Sat.has h mem_kissat_bubble_up bubbleUpSpec_xfree

theorem has_kissat_bubble_down {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bubble_down" bubbleDownSpec :=
  Env.Sat.has h mem_kissat_bubble_down bubbleDownSpec_xfree

theorem has_kissat_push_heap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_push_heap" pushHeapSpec :=
  Env.Sat.has h mem_kissat_push_heap pushHeapSpec_xfree

theorem has_kissat_pop_heap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_pop_heap" popHeapSpec :=
  Env.Sat.has h mem_kissat_pop_heap popHeapSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Heap
