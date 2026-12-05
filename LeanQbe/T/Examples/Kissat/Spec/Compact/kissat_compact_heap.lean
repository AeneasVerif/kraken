/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_heap` (`Spec.Compact.kissat_compact_heap`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `5`-array specification of `kissat_compact_heap(h, ncv)`:
rebuilds the EVSIDS binary max-heap over remapped active variables in `[0 ..< ncv)` using read-only
`score`, `flags`, and `work_stk1` (`map`), modifying only `h.heap_len` (`≤ ncv`), `heap`, and
`pos`. -/
@[expose] def compactHeapSpec : Spec [i64, i64] [] :=
  fun (hp, ncv, ()) m Q _ =>
    ∃ (h : FullHdr) (sc : List (BitVec 64)) (hparr ps fl map : List (BitVec 32))
      (R : Mem 64 → Prop),
      CompactHeapOk h ncv sc hparr ps fl map ∧
      (Eq (h.At hp) ⋆ array64 h.score sc ⋆ array (t := i32) h.heap hparr ⋆
        array (t := i32) h.pos ps ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.work_stk1 map ⋆ R) m ∧
      ∀ (hlen' : BitVec 64) (hparr' ps' : List (BitVec 32)) (m' : Mem 64),
        hlen'.toNat ≤ ncv.toNat →
        hparr'.length = hparr.length → ps'.length = ps.length →
        (Eq ((h.set_heap_len hlen').At hp) ⋆ array64 h.score sc ⋆
          array (t := i32) h.heap hparr' ⋆ array (t := i32) h.pos ps' ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.work_stk1 map ⋆ R) m' →
        Q () m'

theorem compactHeapSpec_xfree : Spec.XFree compactHeapSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
