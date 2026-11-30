/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_fill_u64` (`Spec.Limits.kissat_fill_u64`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T

/-- Small-footprint contract for `kissat_fill_u64(dst, n, val)`: overwrites the first `n` `u64`
elements at `dst` with `val` and preserves `xs.drop n.toNat`. -/
@[expose] def fillU64Spec : Spec [i64, i64, i64] [] :=
  fun (dst, n, val, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      n.toNat ≤ xs.length ∧ n.toNat + 4 < 2 ^ 64 ∧ (array64 dst xs ⋆ R) m ∧
      ∀ m', (array64 dst (List.replicate n.toNat val ++ xs.drop n.toNat) ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
