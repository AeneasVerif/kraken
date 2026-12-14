/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `f64u_inv_u64` (`Spec.Float64.f64u_inv_u64`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- Pure memory-preserving contract for `f64u_inv_u64(k)`. -/
@[expose] def f64uInvU64Spec : Spec [i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Float64
