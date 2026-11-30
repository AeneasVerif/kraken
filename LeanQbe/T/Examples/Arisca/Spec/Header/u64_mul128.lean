/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base

/-!
# Specification of `u64_mul128` (`Arisca.Spec.Header.u64_mul128`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-- WP specification for `u64_mul128(a, b)`. -/
@[expose] def u64Mul128Spec : Spec [i64, i64] [i64, i64] :=
  fun ⟨a, b, ⟨⟩⟩ m Q _ =>
    ∀ lo hi : BitVec 64,
      lo.toNat + 2 ^ 64 * hi.toNat = a.toNat * b.toNat →
      Q (lo, hi, ⟨⟩) m

theorem u64Mul128Spec_xfree : Spec.XFree u64Mul128Spec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Header

end
