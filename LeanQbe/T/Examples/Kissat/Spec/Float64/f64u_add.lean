/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `f64u_add` (`Spec.Float64.f64u_add`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- Pure memory-preserving contract for `f64u_add(a, b)`. -/
@[expose] def f64uAddSpec : Spec [i64, i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

theorem f64uAddSpec_xfree : Spec.XFree f64uAddSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Float64
