/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_dmul` (`Arisca.Spec.Driver.ar_dmul`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_dmul(a, b, c)`. -/
@[expose] def arDmulSpec : Spec [i64, i64, i64] [] :=
  fun ⟨pa, pb, pc, ⟨⟩⟩ m Q _ =>
    ∃ (a b c : List (BitVec 64)) (R : Mem 64 → Prop),
      16 ≤ a.length ∧ 16 ≤ b.length ∧ 16 ≤ c.length ∧
      (array64 pa a ⋆ array64 pb b ⋆ array64 pc c ⋆ R) m ∧ (∀ (c' : List (BitVec 64)) (m' : Mem 64),
        c'.length = c.length → c'.drop 16 = c.drop 16 →
        (∀ σ4 : Nat → Bool, denseEval64 σ4 c' = denseEval64 σ4 a * denseEval64 σ4 b) →
        (array64 pa a ⋆ array64 pb b ⋆ array64 pc c' ⋆ R) m' → Q () m')

theorem arDmulSpec_xfree : Spec.XFree arDmulSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
