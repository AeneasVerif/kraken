/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Heap.kissat_bubble_up
import LeanQbe.T.Examples.Kissat.Proofs.Heap.kissat_bubble_down
import LeanQbe.T.Examples.Kissat.Proofs.Heap.kissat_push_heap
import LeanQbe.T.Examples.Kissat.Proofs.Heap.kissat_pop_heap

/-!
# Segment Certificate Hub for `Kissat.Src.Heap` (`Proofs.Heap`)

Upward-only hub establishing `specs_sigs` and `SegCert [] Src.Heap.fns Spec.Heap.specs`
from the per-function leaf WP proofs under `Proofs/Heap/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Heap

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Heap
open LeanQbe.T.Examples.Kissat.Spec.Heap

/-- Signature correspondence between `Spec.Heap.specs` and `Src.Heap.fns`. -/
public theorem specs_sigs :
    Spec.Heap.specs.map SpecEntry.sig = Src.Heap.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Kissat.Src.Heap` (`4` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Heap.fns Spec.Heap.specs := fun Γ _ hSat => by
  have hUp : Γ.Has "kissat_bubble_up" bubbleUpSpec :=
    SpecTable.has_at hSat 0 rfl (by xfree)
  have hDown : Γ.Has "kissat_bubble_down" bubbleDownSpec :=
    SpecTable.has_at hSat 1 rfl (fun _ _ _ _ _ h => h)
  refine ⟨⟨⟨rfl, rfl, rfl⟩, kissat_bubble_up_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_bubble_down_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_push_heap_wp Γ hUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_pop_heap_wp Γ hDown⟩, trivial⟩

public theorem specs_noExit : Spec.Heap.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Heap.fns, Spec.Heap.specs, [], specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Heap
