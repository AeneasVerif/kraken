/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_mhas_from` (`Arisca.Spec.Poly.ar_mhas_from`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_mhas_from(m, lo, s)`. -/
@[expose] def arMhasFromSpec : Spec [i64, i32, i32] [.bool] :=
  fun ⟨mPtr, lo, s, ⟨⟩⟩ m Q _ =>
    ∃ (base : BitVec 64) (xs : List (BitVec 32)) (off : Nat) (R : Mem 64 → Prop),
      mPtr = base + BitVec.ofNat 64 (4 * off) ∧
      MonoSliceOk xs off xs.length ∧
      (xs.getD off 0#32).toNat + 1 < 2 ^ 32 ∧
      1 ≤ lo.toNat ∧ lo.toNat ≤ (xs.getD off 0#32).toNat + 1 ∧
      (array (t := i32) base xs ⋆ R) m ∧
      (∀ ok : Bool,
        (ok = true → ∃ idx, lo.toNat ≤ idx ∧ idx ≤ (xs.getD off 0#32).toNat ∧
          xs.getD (off + idx) 0#32 = s) →
        (MonoSorted xs off → ok = false → ∀ idx, lo.toNat ≤ idx →
          idx ≤ (xs.getD off 0#32).toNat → xs.getD (off + idx) 0#32 ≠ s) →
        Q (ok, ⟨⟩) m)

theorem arMhasFromSpec_xfree : Spec.XFree arMhasFromSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
