/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.Base

/-!
# Specification of `kissat_transitive_less` (`Spec.Transitive.kissat_transitive_less`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `3`-array read-only specification of `kissat_transitive_less(h, a, b)`:
compares transitive candidate variables `a` and `b` using `flags` (`FL_TRANS`), `score` (when
`stable ≠ 0`), and `q_stamp`, modifying nothing. -/
@[expose] def transitiveLessSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (fl : List (BitVec 32)) (sc : List (BitVec 64))
      (qs : List (BitVec 32)) (R : Mem 64 → Prop),
      TransLessOk fl sc qs a b ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆
        array (t := i32) h.q_stamp qs ⋆ R) m ∧
      ∀ res : Bool, Q (res, ()) m

theorem transitiveLessSpec_xfree : Spec.XFree transitiveLessSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Transitive
