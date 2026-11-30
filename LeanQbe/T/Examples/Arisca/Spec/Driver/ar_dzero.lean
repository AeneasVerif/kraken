/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_dzero` (`Arisca.Spec.Driver.ar_dzero`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_dzero(d)`. -/
@[expose] def arDzeroSpec : Spec [i64] [] :=
  fun ⟨dPtr, ⟨⟩⟩ m Q _ =>
    ∃ (d : List (BitVec 64)) (R : Mem 64 → Prop), 16 ≤ d.length ∧
      (array64 dPtr d ⋆ R) m ∧ (∀ (d' : List (BitVec 64)) (m' : Mem 64),
        d'.length = d.length → d'.drop 16 = d.drop 16 → (∀ i < 16, d'.getD i 0#64 = 0#64) →
        (∀ σ4 : Nat → Bool, denseEval64 σ4 d' = 0#64) → (array64 dPtr d' ⋆ R) m' → Q () m')

theorem arDzeroSpec_xfree : Spec.XFree arDzeroSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
