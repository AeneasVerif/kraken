/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.Base

/-!
# Specification of `kissat_pop_heap` (`Spec.Heap.kissat_pop_heap`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Heap

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Specification of `kissat_pop_heap(h)`: updates only `h.heap_len`, `heap`, and `pos` while
preserving array lengths, returning `0xFFFFFFFF#64` or a variable index `< h.cur_vars`. -/
@[expose] def popHeapSpec : Spec [i64] [i64] := fun (p, ()) m Q _ =>
  ∃ (h : FullHdr) (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
    HeapOk h hp ps sc ∧ (HeapMem p h hp ps sc ⋆ R) m ∧
    ∀ r hl' hp' ps' m', (r = 0xFFFFFFFF#64 ∨ r.toNat < h.cur_vars.toNat) →
      (0 < h.heap_len.toNat ∧ h.heap_len.toNat ≤ h.cur_vars.toNat → hl' = h.heap_len - 1#64) →
      hp'.length = hp.length → ps'.length = ps.length →
      (HeapMem p (h.set_heap_len hl') hp' ps' sc ⋆ R) m' → Q (r, ()) m'

theorem popHeapSpec_xfree : Spec.XFree popHeapSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Heap
