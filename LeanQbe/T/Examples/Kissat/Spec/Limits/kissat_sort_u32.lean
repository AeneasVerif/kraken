/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_sort_u32` (`Spec.Limits.kissat_sort_u32`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T

/-- Small-footprint contract for `kissat_sort_u32(arr, n)`: permutes the first `n` `u32` elements
of `arr` in place while preserving its length and suffix `k ≥ n`. -/
@[expose] def sortU32Spec : Spec [i64, i32] [] :=
  fun (arr_ptr, n, ()) m Q _ =>
    ∃ (arr : List (BitVec 32)) (R : Mem 64 → Prop),
      n.toNat ≤ arr.length ∧ (array (t := i32) arr_ptr arr ⋆ R) m ∧
      ∀ (arr' : List (BitVec 32)) (m' : Mem 64),
        arr'.length = arr.length → List.Perm (arr'.take n.toNat) (arr.take n.toNat) →
        (∀ k, n.toNat ≤ k → arr'[k]? = arr[k]?) →
        (array (t := i32) arr_ptr arr' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
