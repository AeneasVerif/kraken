/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_mask6` (`Arisca.Spec.Driver.ar_mask6`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_mask6(j)`. -/
@[expose] def arMask6Spec : Spec [i32] [i64] :=
  fun ⟨j, ⟨⟩⟩ m Q _ =>
    j.toNat < 6 ∧ Q (BitVec.ofNat 64 (xmask j.toNat), ⟨⟩) m

theorem arMask6Spec_xfree : Spec.XFree arMask6Spec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
