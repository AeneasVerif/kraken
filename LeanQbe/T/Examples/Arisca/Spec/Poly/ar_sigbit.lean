/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_sigbit` (`Arisca.Spec.Poly.ar_sigbit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_sigbit(sym)` (total `u64` Bloom hash bit). -/
@[expose] def arSigbitSpec : Spec [i32] [i64] :=
  fun ⟨sym, ⟨⟩⟩ m Q _ => ∀ ret : BitVec 64, ret = sigBit sym → Q (ret, ⟨⟩) m

theorem arSigbitSpec_xfree : Spec.XFree arSigbitSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
