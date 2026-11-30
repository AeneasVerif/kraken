/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.Base

/-!
# Specification of `ar_pvarint` (`Arisca.Spec.Parse.ar_pvarint`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_pvarint(b, n, pos)`. -/
@[expose] def arPvarintSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun ⟨b, n, pos, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes b bs ⋆ R) m ∧
      (∀ (ok : Bool) (p' : BitVec 64) (v : BitVec 32),
        (ok = true →
          pos.toNat < p'.toNat ∧ p'.toNat ≤ n.toNat ∧
          (∀ {β : Type} (fail : β) (k : Nat → List Nat → β),
            pvar fail ((toNatBytes bs).drop pos.toNat) k =
              k v.toNat ((toNatBytes bs).drop p'.toNat))) →
        Q (ok, p', v, ⟨⟩) m)

theorem arPvarintSpec_xfree : Spec.XFree arPvarintSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Parse

end
