/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.Base

/-!
# Specification of `ar_pch` (`Arisca.Spec.Parse.ar_pch`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_pch(b, n, pos, c)`. -/
@[expose] def arPchSpec : Spec [i64, i64, i64, i8] [.bool, i64] :=
  fun ⟨b, n, pos, c, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes b bs ⋆ R) m ∧
      (∀ (ok : Bool) (p' : BitVec 64),
        ((pos.toNat < n.toNat ∧ (bs.getD pos.toNat 0).toNat = c.toNat →
          ok = true ∧ p' = pos + 1 ∧ p'.toNat = pos.toNat + 1 ∧ pos.toNat + 1 ≤ n.toNat) ∧
         (¬ (pos.toNat < n.toNat ∧ (bs.getD pos.toNat 0).toNat = c.toNat) →
          ok = false ∧ p' = pos)) →
        Q (ok, p', ⟨⟩) m)

theorem arPchSpec_xfree : Spec.XFree arPchSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Parse

end
