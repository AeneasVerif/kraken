/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.Base

/-!
# Canonical Upward-Only Specification Module for `Heap` (`Spec.Heap`)

Coalesced specification module defining `Heap` contracts and `specs` matching
`Src.Heap.fns` 1-to-1 (`0` `Src.*` / `Proof.*` imports, `1` protected-caller projection).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Heap

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Specification of `kissat_bubble_down(h, v)`: preserves `h` and `score`, mutates only `heap`
and `pos` while keeping their lengths. -/
@[expose] def bubbleDownSpec : Spec [i64, i32] [] := fun (p, _v, ()) m Q _ =>
  ∃ (h : FullHdr) (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
    HeapOk h hp ps sc ∧ (HeapMem p h hp ps sc ⋆ R) m ∧
    ∀ hp' ps' m', hp'.length = hp.length → ps'.length = ps.length →
      (HeapMem p h hp' ps' sc ⋆ R) m' → Q () m'

/-- Specification of `kissat_push_heap(h, v)`: updates only `h.heap_len`, `heap`, and `pos`
while preserving array lengths. -/
@[expose] def pushHeapSpec : Spec [i64, i32] [] := fun (p, _v, ()) m Q _ =>
  ∃ (h : FullHdr) (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
    HeapOk h hp ps sc ∧ (HeapMem p h hp ps sc ⋆ R) m ∧
    ∀ hl' hp' ps' m', hp'.length = hp.length → ps'.length = ps.length →
      (HeapMem p (h.set_heap_len hl') hp' ps' sc ⋆ R) m' → Q () m'

/-- Specification of `kissat_bubble_up(h, v)`: preserves `h` and `score`, mutates only `heap`
and `pos` while keeping their lengths. -/
@[expose] def bubbleUpSpec : Spec [i64, i32] [] := fun (p, _v, ()) m Q _ =>
  ∃ (h : FullHdr) (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
    HeapOk h hp ps sc ∧ (HeapMem p h hp ps sc ⋆ R) m ∧
    ∀ hp' ps' m', hp'.length = hp.length → ps'.length = ps.length →
      (HeapMem p h hp' ps' sc ⋆ R) m' → Q () m'

/-- Specification of `kissat_pop_heap(h)`: updates only `h.heap_len`, `heap`, and `pos` while
preserving array lengths, returning `0xFFFFFFFF#64` or a variable index `< h.cur_vars`. -/
@[expose] def popHeapSpec : Spec [i64] [i64] := fun (p, ()) m Q _ =>
  ∃ (h : FullHdr) (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
    HeapOk h hp ps sc ∧ (HeapMem p h hp ps sc ⋆ R) m ∧
    ∀ r hl' hp' ps' m', (r = 0xFFFFFFFF#64 ∨ r.toNat < h.cur_vars.toNat) →
      (0 < h.heap_len.toNat ∧ h.heap_len.toNat ≤ h.cur_vars.toNat → hl' = h.heap_len - 1#64) →
      hp'.length = hp.length → ps'.length = ps.length →
      (HeapMem p (h.set_heap_len hl') hp' ps' sc ⋆ R) m' → Q (r, ()) m'

/-- Canonical `SpecEntry` table matching `Src.Heap.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_bubble_up", [i64, i32], [], bubbleUpSpec, true⟩
  , ⟨"kissat_bubble_down", [i64, i32], [], bubbleDownSpec, true⟩
  , ⟨"kissat_push_heap", [i64, i32], [], pushHeapSpec, true⟩
  , ⟨"kissat_pop_heap", [i64], [i64], popHeapSpec, true⟩ ]

theorem has_kissat_push_heap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_push_heap" pushHeapSpec :=
  Env.Sat.has h (List.mem_of_getElem? (rfl : specs[2]? = some _)) (fun _ _ _ _ _ h => h)

end LeanQbe.T.Examples.Kissat.Spec.Heap
