/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_daxpy` (`Arisca.Spec.Driver.ar_daxpy`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_daxpy(y, k, x)`. -/
@[expose] def arDaxpySpec : Spec [i64, i64, i64] [] :=
  fun ⟨py, k, px, ⟨⟩⟩ m Q _ =>
    ∃ (y x : List (BitVec 64)) (R : Mem 64 → Prop), 16 ≤ y.length ∧ 16 ≤ x.length ∧
      (array64 py y ⋆ array64 px x ⋆ R) m ∧ (∀ (y' : List (BitVec 64)) (m' : Mem 64),
        y'.length = y.length → y'.drop 16 = y.drop 16 →
        (∀ i < 16, y'.getD i 0#64 = y.getD i 0#64 + k * x.getD i 0#64) →
        (∀ σ4 : Nat → Bool, denseEval64 σ4 y' = denseEval64 σ4 y + k * denseEval64 σ4 x) →
        (array64 py y' ⋆ array64 px x ⋆ R) m' → Q () m')

theorem arDaxpySpec_xfree : Spec.XFree arDaxpySpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
