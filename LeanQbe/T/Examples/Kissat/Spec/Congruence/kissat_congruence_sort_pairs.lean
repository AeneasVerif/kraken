/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_sort_pairs`
(`Spec.Congruence.kissat_congruence_sort_pairs`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T

/-- Pure `array (t := i32)` specification of
`kissat_congruence_sort_pairs(a, n)`. -/
@[expose] def congSortPairsSpec : Spec [i64, i64] [] :=
  fun (ap, n, ()) m Q _ =>
    ∃ (P : BitVec 32 → BitVec 32 → Prop) (a : List (BitVec 32)) (R : Mem 64 → Prop),
      2 * n.toNat ≤ a.length ∧ a.length < 2 ^ 61 ∧
      CongPairsOk P a n.toNat ∧ (array (t := i32) ap a ⋆ R) m ∧
      ∀ a' m',
        a'.length = a.length → CongPairsOk P a' n.toNat →
        (∀ idx, 2 * n.toNat ≤ idx → a'[idx]? = a[idx]?) →
        (array (t := i32) ap a' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
