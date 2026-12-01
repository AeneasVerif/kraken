/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_max_u64` (`Spec.Limits.kissat_max_u64`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T

/-- Pure contract for `kissat_max_u64(a, b)`: returns `if b < a then a else b`. -/
@[expose] def maxU64Spec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ => Q (if b < a then a else b, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Limits
