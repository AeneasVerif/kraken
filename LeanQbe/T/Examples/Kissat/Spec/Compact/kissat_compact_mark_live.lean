/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_mark_live` (`Spec.Compact.kissat_compact_mark_live`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `6`-array specification of `kissat_compact_mark_live(h)`:
scans active variables, binary watches, and live arena clauses to mark live variables in
`work_stk1` (`FullHdr`, `values`, `flags`, `watch_vec`, `watch_stk`, and `arena` are read-only). -/
@[expose] def compactMarkLiveSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl wvec wstk ar ws1 : List (BitVec 32))
      (R : Mem 64 → Prop),
      CompactMarkLiveOk h vals fl wvec wstk ar ws1 ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = ws1.length →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
          array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1' ⋆ R) m' →
        Q () m'

theorem compactMarkLiveSpec_xfree : Spec.XFree compactMarkLiveSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
