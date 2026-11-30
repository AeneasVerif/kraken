/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Src.Heap
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Heap.Shim

/-!
# Flipped Specification Table & Legacy Adapters for `Kissat.Src.Heap` (`Proof.Heap.Spec`)

Flips `specs` to the small-footprint `Spec.Heap.specs` table while preserving all legacy
`has_*` contracts (`fullHeapUpSpec`, `fullHeapDownSpec`, `fullHeapPushSpec`, `fullHeapPopSpec`)
via `Proof.Heap.Shim` (`LegacyBridge`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Heap.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Src

theorem fullHeapUpSpec_xfree : Spec.XFree fullHeapUpSpec := by xfree

theorem fullHeapDownSpec_xfree : Spec.XFree fullHeapDownSpec := by xfree

theorem fullHeapPushSpec_xfree : Spec.XFree fullHeapPushSpec := by xfree

theorem fullHeapPopSpec_xfree : Spec.XFree fullHeapPopSpec := by xfree

/-- Flipped canonical `SpecEntry` table (`Spec.Heap.specs`), matching `Src.Heap.fns` 1-to-1. -/
abbrev specs : List SpecEntry := Examples.Kissat.Spec.Heap.specs

theorem specs_sigs : specs.map SpecEntry.sig = Heap.fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup :=
  Examples.Kissat.Spec.Heap.specs_nodup

theorem specs_noExit : specs.all SpecEntry.noExit = true :=
  Examples.Kissat.Spec.Heap.specs_noExit

theorem has_kissat_bubble_up {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bubble_up" fullHeapUpSpec :=
  (Examples.Kissat.Spec.Heap.has_kissat_bubble_up h).of_le Proof.Heap.bubbleUp_legacy_le

theorem has_kissat_bubble_down {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_bubble_down" fullHeapDownSpec :=
  (Examples.Kissat.Spec.Heap.has_kissat_bubble_down h).of_le Proof.Heap.bubbleDown_legacy_le

theorem has_kissat_push_heap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_push_heap" fullHeapPushSpec :=
  (Examples.Kissat.Spec.Heap.has_kissat_push_heap h).of_le Proof.Heap.pushHeap_legacy_le

theorem has_kissat_pop_heap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_pop_heap" fullHeapPopSpec :=
  (Examples.Kissat.Spec.Heap.has_kissat_pop_heap h).of_le Proof.Heap.popHeap_legacy_le

end LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
