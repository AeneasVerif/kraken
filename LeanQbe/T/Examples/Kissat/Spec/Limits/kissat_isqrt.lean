/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_isqrt` (`Spec.Limits.kissat_isqrt`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T

/-- Pure contract for `kissat_isqrt(x)`: returns the integer square root (`x ≤ 1` -> `x`,
`2 ≤ x` -> positive `r` with `r^2 ≤ x < (r + 1)^2`), allocating and touching no memory. -/
@[expose] def isqrtSpec : Spec [i64] [i64] := fun (x, ()) m Q _ =>
  ∀ r : BitVec 64,
    r.toNat * r.toNat ≤ x.toNat →
    (x.toNat ≤ 1 → r = x) →
    (2 ≤ x.toNat → 1 ≤ r.toNat ∧ x.toNat < (r.toNat + 1) * (r.toNat + 1)) →
    Q (r, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Limits
