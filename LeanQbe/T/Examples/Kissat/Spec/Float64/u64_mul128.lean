/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `u64_mul128` (`Spec.Float64.u64_mul128`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Float64

open LeanQbe.T

/-- Pure memory-preserving contract for `u64_mul128(a, b)` returning `(lo, hi)`. -/
@[expose] def u64Mul128Spec : Spec [i64, i64] [i64, i64] :=
  fun _ m Q _ => ∀ lo hi : BitVec 64, Q (lo, hi, ()) m

theorem u64Mul128Spec_xfree : Spec.XFree u64Mul128Spec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Float64
