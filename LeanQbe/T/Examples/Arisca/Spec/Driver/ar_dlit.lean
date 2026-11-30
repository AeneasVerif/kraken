/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_dlit` (`Arisca.Spec.Driver.ar_dlit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_dlit(d, j, neg)`. -/
@[expose] def arDlitSpec : Spec [i64, i32, i32] [] :=
  fun ⟨dPtr, j, neg, ⟨⟩⟩ m Q _ =>
    ∃ (d : List (BitVec 64)) (R : Mem 64 → Prop), 16 ≤ d.length ∧ j.toNat < 4 ∧
      (array64 dPtr d ⋆ R) m ∧ (∀ (d' : List (BitVec 64)) (m' : Mem 64),
        d'.length = d.length → d'.drop 16 = d.drop 16 → (∀ σ4 : Nat → Bool, denseEval64 σ4 d' =
          if neg ≠ 0#32 then 1#64 - (if σ4 j.toNat then 1#64 else 0#64)
          else (if σ4 j.toNat then 1#64 else 0#64)) →
        (array64 dPtr d' ⋆ R) m' → Q () m')

theorem arDlitSpec_xfree : Spec.XFree arDlitSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
