/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `f64u_msb64` (`Spec.Float64.f64u_msb64`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- Pure memory-preserving contract for `f64u_msb64(x)`, certifying `MsbBound x r`. -/
@[expose] def f64uMsb64Spec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => ∀ r : BitVec 64, MsbBound x r → Q (r, ()) m

theorem f64uMsb64Spec_xfree : Spec.XFree f64uMsb64Spec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Float64
