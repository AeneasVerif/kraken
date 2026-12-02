/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_bsearch_u64`
(`Spec.Congruence.kissat_congruence_bsearch_u64`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T

/-- Pure `array64` specification of `kissat_congruence_bsearch_u64(a, lo, hi, key)`. -/
@[expose] def congBsearchU64Spec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (a, lo, hi, key, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ xs.length ∧ xs.length < 2 ^ 61 ∧
      SortedRange64 xs lo.toNat hi.toNat ∧
      (array64 a xs ⋆ R) m ∧
      ∀ r : Bool,
        (r = true ↔ ∃ idx, lo.toNat ≤ idx ∧ idx < hi.toNat ∧ xs[idx]? = some key) →
        Q (r, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Congruence
