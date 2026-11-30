/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_nlogpown` (`Spec.Float64.kissat_nlogpown`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- Pure memory-preserving contract for `kissat_nlogpown(count, exponent)`. -/
@[expose] def kissatNlogpownSpec : Spec [i64, i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

theorem kissatNlogpownSpec_xfree : Spec.XFree kissatNlogpownSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Float64
