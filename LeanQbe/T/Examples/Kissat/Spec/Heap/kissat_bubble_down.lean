/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.Base

/-!
# Specification of `kissat_bubble_down` (`Spec.Heap.kissat_bubble_down`)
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

theorem bubbleDownSpec_xfree : Spec.XFree bubbleDownSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Heap
