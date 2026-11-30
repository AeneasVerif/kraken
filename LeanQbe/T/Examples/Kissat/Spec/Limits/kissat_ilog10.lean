/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_ilog10` (`Spec.Limits.kissat_ilog10`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T

/-- Pure contract for `kissat_ilog10(x)`: returns `r` in `1..19` with no memory side effects. -/
@[expose] def ilog10Spec : Spec [i64] [i64] := fun (_x, ()) m Q _ =>
  ∀ r : BitVec 64, 1 ≤ r.toNat → r.toNat ≤ 19 → Q (r, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Limits
