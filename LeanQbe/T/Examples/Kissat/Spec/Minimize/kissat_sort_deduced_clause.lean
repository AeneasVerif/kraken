/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.Base

/-!
# Specification of `kissat_sort_deduced_clause` (`Spec.Minimize.kissat_sort_deduced_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.ExtHashMap

/-- Small-footprint specification of `kissat_sort_deduced_clause(h)`: level-only sort of
`tmp[1 ..< tmp_len)` keeping `tmp[0]` fixed (`FullHdr` unchanged; `wsort` untouched when
`tmp_len ≤ 32`). -/
@[expose] def kissatSortDeducedClauseSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      SortDeducedPre h tmp lvl wsort ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort ⋆ R) m ∧
      ∀ tmp' wsort' m',
        SortDeducedPost h tmp lvl wsort tmp' wsort' →
        (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
        Q () m'

theorem kissatSortDeducedClauseSpec_xfree : Spec.XFree kissatSortDeducedClauseSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Minimize
