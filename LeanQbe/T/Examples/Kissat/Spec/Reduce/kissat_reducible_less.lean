/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base

/-!
# Specification of `kissat_reducible_less` (`Spec.Reduce.kissat_reducible_less`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reduce

open LeanQbe.T

/-- Small-footprint read-only specification of `kissat_reducible_less(ar, a, b)`. -/
@[expose] def reducibleLessSpec : Spec [i64, i32, i32] [.bool] :=
  fun (arp, a, b, ()) m Q _ =>
    ∃ (ar : List (BitVec 32)) (R : Mem 64 → Prop),
      a.toNat + 2 < ar.length ∧ b.toNat + 2 < ar.length ∧
      (array (t := i32) arp ar ⋆ R) m ∧
      Q (reducibleLess ar a b, ()) m

theorem reducibleLessSpec_xfree : Spec.XFree reducibleLessSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Reduce
