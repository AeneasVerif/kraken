/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_mvanish` (`Arisca.Spec.Poly.ar_mvanish`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_mvanish(cx, m)` checking HA vanishing pairs. -/
@[expose] def arMvanishSpec : Spec [i64, i64] [.bool] :=
  fun ⟨cx, mPtr, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (partnerArr : List (BitVec 32))
      (mBase : BitVec 64) (mArr : List (BitVec 32)) (mOff : Nat)
      (σ : Nat → Bool) (R : Mem 64 → Prop),
      mPtr = mBase + BitVec.ofNat 64 (4 * mOff) ∧
      MonoSliceOk mArr mOff mArr.length ∧
      (mArr.getD mOff 0#32).toNat + 1 < 2 ^ 32 ∧
      2 * s.n_nets.toNat ≤ 2 ^ 32 ∧
      PartnerRep σ s.n_nets.toNat partnerArr ∧
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) mBase mArr ⋆ R) m ∧
      (∀ ok : Bool,
        (ok = true → monoValL σ (symListAt mArr mOff) = false) →
        Q (ok, ⟨⟩) m)

theorem arMvanishSpec_xfree : Spec.XFree arMvanishSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
