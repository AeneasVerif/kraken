/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.Base

/-!
# Specification of `kissat_transitive_sort_candidates`
(`Spec.Transitive.kissat_transitive_sort_candidates`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `3`-array specification of `kissat_transitive_sort_candidates(h, n)`:
in-place Knuth-gap Shell sort of `work_stk1[0 ..< n)` keyed by `score` (`stable ≠ 0`) or `q_stamp`
(`stable = 0`), leaving `FullHdr`, `score`, and `q_stamp` unchanged. -/
@[expose] def transitiveSortCandidatesSpec : Spec [i64, i64] [] :=
  fun (hp, n, ()) m Q _ =>
    ∃ (h : FullHdr) (ws1 : List (BitVec 32)) (sc : List (BitVec 64))
      (qs : List (BitVec 32)) (R : Mem 64 → Prop),
      TransSortOk ws1 sc qs n ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.score sc ⋆
        array (t := i32) h.q_stamp qs ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = ws1.length →
        TransCandsSubset ws1 ws1' n.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆ array64 h.score sc ⋆
          array (t := i32) h.q_stamp qs ⋆ R) m' →
        Q () m'

theorem transitiveSortCandidatesSpec_xfree : Spec.XFree transitiveSortCandidatesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Transitive
