/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Wp
public import LeanQbe.T.Examples.Kissat.Src.Heap
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Segment Certificate for `Kissat.Src.Heap` (`Proof.Heap.Cert`)

Establishes `SegCert [] Src.Heap.fns Heap.Spec.specs` using `CanonicalEnv`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Heap

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Heap

/-- Canonical segment certificate for `Kissat.Src.Heap` (`4` functions, `deps = []`). -/
theorem cert : SegCert ([] : List SpecEntry) Src.Heap.fns Spec.specs := fun Γ _ hSat => by
  have hUp := Spec.has_kissat_bubble_up hSat
  have hDown := Spec.has_kissat_bubble_down hSat
  refine ⟨⟨⟨rfl, rfl, rfl⟩, kissat_bubble_up_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_bubble_down_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_push_heap_wp Γ hUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_pop_heap_wp Γ hDown⟩, trivial⟩

end LeanQbe.T.Examples.Kissat.Proof.Heap
