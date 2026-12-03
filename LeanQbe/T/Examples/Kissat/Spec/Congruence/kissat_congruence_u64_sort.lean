/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_u64_sort` (`Spec.Congruence.kissat_congruence_u64_sort`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T

/-- Pure `array64` specification of `kissat_congruence_u64_sort(a, n)`. -/
@[expose] def congU64SortSpec : Spec [i64, i64] [] :=
  fun (a, n, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      n.toNat ≤ xs.length ∧ xs.length < 2 ^ 61 ∧
      (array64 a xs ⋆ R) m ∧
      ∀ (xs' : List (BitVec 64)) (m' : Mem 64),
        xs'.length = xs.length →
        (∀ k, n.toNat ≤ k → k < xs.length → xs'[k]? = xs[k]?) →
        (∀ k < n.toNat, ∃ j < n.toNat, xs'[k]? = xs[j]?) →
        SortedRange64 xs' 0 n.toNat →
        (array64 a xs' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
