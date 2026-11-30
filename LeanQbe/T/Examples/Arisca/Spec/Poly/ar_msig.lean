/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_msig` (`Arisca.Spec.Poly.ar_msig`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_msig(m)` (64-bit Bloom signature of monomial slice). -/
@[expose] def arMsigSpec : Spec [i64] [i64] :=
  fun ⟨mPtr, ⟨⟩⟩ m Q _ =>
    ∃ (base : BitVec 64) (xs : List (BitVec 32)) (off : Nat) (R : Mem 64 → Prop),
      mPtr = base + BitVec.ofNat 64 (4 * off) ∧
      MonoSliceOk xs off xs.length ∧
      (xs.getD off 0#32).toNat + 1 < 2 ^ 32 ∧
      (array (t := i32) base xs ⋆ R) m ∧
      (∀ sig : BitVec 64,
        (∀ x ∈ symListAt xs off, (sig &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64) →
        Q (sig, ⟨⟩) m)

theorem arMsigSpec_xfree : Spec.XFree arMsigSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
