/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base

/-!
# Specification of `kissat_reducible_sift` (`Spec.Reduce.kissat_reducible_sift`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reduce

open LeanQbe.T

/-- Small-footprint specification of `kissat_reducible_sift(ar, rr, start, n)`: sifts `rr[0 ..< n)`
in place while keeping `ar` and `rr[n ..)` untouched. -/
@[expose] def reducibleSiftSpec : Spec [i64, i64, i64, i64] [] :=
  fun (arp, rrp, start, n, ()) m Q _ =>
    ∃ (ar rr : List (BitVec 32)) (R : Mem 64 → Prop),
      start.toNat ≤ n.toNat ∧ n.toNat ≤ rr.length ∧ n.toNat < 2 ^ 62 ∧
      RedRefsBounded ar rr n.toNat ∧
      (array (t := i32) arp ar ⋆ array (t := i32) rrp rr ⋆ R) m ∧
      ∀ rr' m',
        rr'.length = rr.length →
        (∀ k, n.toNat ≤ k → rr'[k]? = rr[k]?) →
        RedRefsSubset rr rr' n.toNat →
        (array (t := i32) arp ar ⋆ array (t := i32) rrp rr' ⋆ R) m' →
        Q () m'

theorem reducibleSiftSpec_xfree : Spec.XFree reducibleSiftSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Reduce
