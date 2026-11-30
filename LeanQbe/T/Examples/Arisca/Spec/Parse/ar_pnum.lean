/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.Base

/-!
# Specification of `ar_pnum` (`Arisca.Spec.Parse.ar_pnum`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_pnum(b, n, pos)`. -/
@[expose] def arPnumSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun ⟨b, n, pos, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes b bs ⋆ R) m ∧
      (∀ (ok : Bool) (p' : BitVec 64) (v : BitVec 32),
        (ok = true →
          pos.toNat < p'.toNat ∧ p'.toNat ≤ n.toNat ∧
          (p'.toNat < n.toNat → isDigit (bs.getD p'.toNat 0).toNat = false) ∧
          (∀ (term : Nat) {β : Type} (fail : β) (k : Nat → List Nat → β),
            p'.toNat < n.toNat → (bs.getD p'.toNat 0).toNat = term →
            pnum term fail ((toNatBytes bs).drop pos.toNat) k =
              k v.toNat ((toNatBytes bs).drop (p'.toNat + 1)))) →
        Q (ok, p', v, ⟨⟩) m)

theorem arPnumSpec_xfree : Spec.XFree arPnumSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Parse

end
